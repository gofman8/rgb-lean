import Rgb.Lib.HubClient

/-!
# Bitcoin sync

A sync brings BDK's view (`Lib.Bdk`) up to date through the session's indexer (`Lib.Indexer`); a
colored sync then updates the TXOs of the database. An Electrum or Esplora sync asks for the
history of a set of a keychain's scripts. The strategies: a full scan of every script from index 0
until a run of unused ones, a full sync of the revealed scripts, and a fast sync of the scripts to
watch (colored: those of pending witness receives and of the wallet's unconfirmed spends; vanilla:
the last ones). Every request also checks the unconfirmed transactions paying the wallet from
outside, evicting those no longer reported, and a fast sync watches the scripts of recently
dropped transactions.

A Bitcoin Core sync is the same whatever the keychain and strategy: the node's blocks above the
point where BDK's local chain agrees with the node's (with a block filter index, those matching
the scripts of both keychains), then its mempool, evicting at the node's tip the wallet's
unconfirmed transactions it lacks.

A sync fails with the indexer's error when it does not answer; its updates always connect, so a
sync gives no `failedBdkSync` error.
-/

namespace Rgb.Lib

/-- Which keychain a sync queries (`SyncKeychain`). -/
inductive SyncKeychain where
  | colored
  /-- The vanilla keychain; a fast sync checks `lookback` scripts before the last used one. -/
  | vanilla (lookback : Nat)
  deriving DecidableEq, Repr, Inhabited

def SyncKeychain.kind : SyncKeychain → KeychainKind
  | .colored => .external
  | .vanilla _ => .internal

/-- How a sync builds its request (`SyncStrategy`). -/
inductive SyncStrategy where
  /-- Every script from index 0 until `indexerStopGap` unused ones in a row. -/
  | fullScan
  /-- Every revealed script. -/
  | fullSync
  /-- The scripts to watch. -/
  | fastSync
  deriving DecidableEq, Repr, Inhabited

structure SyncOptions where
  keychain : SyncKeychain
  strategy : SyncStrategy
  deriving DecidableEq, Repr, Inhabited

/-- A pending witness script a colored sync watches (`WatchedWitnessScript`): whether its receive
is pending, and whether more transfers can pay it (reusable invoice or reused address). -/
structure WatchedScript where
  pending : Bool := false
  shared : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The script a recipient id pays (`script_buf_from_recipient_id`): a witness output's; none for
a blinded seal. The ids the database stores always parse. -/
def scriptOfRecipientId (rid : String) : Option Script :=
  match Beneficiary.parse rid with
  | .ok (_, .witnessVout s) => some s
  | _ => none

/-- `s` added to a list of scripts unless there (`ON CONFLICT DO NOTHING`). -/
def addScript (l : List Script) (s : Script) : List Script := if l.contains s then l else l ++ [s]

namespace Wallet

/-! ## Pending witness scripts -/

/-- `reconcile_pending_witness` at `now`: the pending witness scripts kept, with whether their
receive is pending and shared. A live reusable invoice's witness script is pending and shared; an
incoming witness transfer pending, or failed within the grace time, makes its script pending if
it is, shared if it has a receive directory. Any other script goes; a TXO flagged as pending
witness whose receive (by its receive coloring, else by the script BDK's graph shows it paying) is
not pending is unflagged. -/
def reconcilePendingWitness (w : Wallet) (now : Nat) : Wallet × List (Script × WatchedScript) :=
  let db := w.db
  let flagged := db.txos.filter (·.pendingWitness)
  if db.pendingWitnessScripts.isEmpty && flagged.isEmpty then (w, []) else
  let witness (t : DbTransfer) : Bool := match t.recipientType with
    | some (.witness _) => true
    | _ => false
  let upsert (m : List (Script × WatchedScript)) (s : Script) (f : WatchedScript → WatchedScript) :=
    if m.any (·.1 == s) then m.map fun (k, x) => if k == s then (k, f x) else (k, x)
    else m ++ [(s, f {})]
  let invoiceScripts := (db.invoices.filter (·.live now)).filterMap fun i =>
    ((db.transfers.filter fun t => t.invoiceIdx == some i.idx && witness t).findSome?
      (·.recipientId)).bind scriptOfRecipientId
  let receives := invoiceScripts.foldl (fun m s => upsert m s fun _ => ⟨true, true⟩) []
  let recent := db.transfers.filterMap fun t =>
    (db.batchOfAssetTransfer? t.assetTransferIdx).bind fun b =>
      if b.incoming && (b.status.isPending ||
          (b.status == .failed && now < b.updatedAt + w.failedWitnessReceiveGraceSecs)) &&
          witness t then
        (t.recipientId.bind scriptOfRecipientId).map (t, b, ·)
      else none
  let receives := recent.foldl (fun m (t, b, s) => upsert m s fun x =>
    ⟨x.pending || b.status.isPending, x.shared || t.receiveDir.isSome⟩) receives
  let byTransfer := recent.map fun (t, b, _) => (t.assetTransferIdx, b)
  let kept := db.pendingWitnessScripts.filterMap fun s => (receives.lookup s).map (s, ·)
  let pendingTxo (t : DbTxo) : Bool :=
    match (db.colorings.filter fun c => c.txoIdx == t.idx && c.type == .receive).findSome?
      (byTransfer.lookup ·.assetTransferIdx) with
    | some b => b.status.isPending
    | none => ((w.bdk.txout? t.outpoint).bind (receives.lookup ·.script)).any (·.pending)
  let unflag (t : DbTxo) : DbTxo :=
    if t.pendingWitness && !pendingTxo t then { t with pendingWitness := false } else t
  ({ w with db := { db with txos := db.txos.map unflag
                            pendingWitnessScripts := kept.map (·.1) } }, kept)

/-! ## Requests -/

/-- The vanilla scripts a fast sync checks: the revealed ones from `lookback` before the last used
one (else the last revealed) to the last revealed (`fast_sync_vanilla_spks`). -/
def fastSyncVanillaSpks (w : Wallet) (lookback : Nat) : List Script :=
  if w.vanillaNext == 0 then [] else
  let start := ((w.lastUsedIndex .internal).getD (w.vanillaNext - 1)) - lookback
  ((List.range w.vanillaNext).filter (start ≤ ·)).map w.vanillaScript

/-- The colored scripts of the wallet's unconfirmed spends: per unconfirmed canonical transaction,
the script of its first input spending a colored output (`unconfirmed_colored_spks`). -/
def unconfirmedColoredSpks (w : Wallet) : List Script :=
  ((w.canonicalTxs.filter (·.2.isNone)).filterMap fun (tx, _) =>
    tx.inputs.findSome? fun i => (w.indexedTxout? i.prevout).bind fun (kc, _, o) =>
      if kc == .external then some o.script else none).eraseDups

/-- Scripts of `kc` that unconfirmed canonical transactions spending no output of the wallet pay,
each with the transaction paying it (`incoming_unconfirmed_spk_txids`): a request expects them,
evicting a transaction the indexer no longer reports for its script. -/
def incomingUnconfirmed (w : Wallet) (kc : KeychainKind) : List (Script × Txid) :=
  let incoming := w.canonicalTxs.filter fun (tx, h) =>
    h.isNone && tx.inputs.all (w.indexedTxout? ·.prevout |>.isNone)
  incoming.flatMap fun (tx, _) =>
    (tx.outputs.filter fun o => (w.ownerOf o.script).any (·.1 == kc)).map (·.script, tx.txid)

/-- Scripts of `kc` that graph transactions not canonical pay, seen or evicted within
`droppedTxWatchSecs` of `now`, leaving out those spending an output a confirmed canonical
transaction spends, and their descendants (`non_canonical_txs_spks`). -/
def nonCanonicalSpks (w : Wallet) (kc : KeychainKind) (now : Nat) : List Script := Id.run do
  let canon := w.canonicalTxs
  let confirmedSpends :=
    (canon.filter (·.2.isSome)).flatMap fun (tx, _) => tx.inputs.map (·.prevout)
  let recent (b : BdkTx) : Bool := match b.lastSeen, b.lastEvicted with
    | some s, some e => now - max s e ≤ droppedTxWatchSecs
    | some t, none | none, some t => now - t ≤ droppedTxWatchSecs
    | none, none => false
  let mut alive := w.bdk.txs.filter fun b => recent b && !canon.any (·.1.txid == b.tx.txid)
  let mut dead : List Txid := []
  for _ in [0:alive.length + 1] do
    let isDead (b : BdkTx) : Bool := b.tx.inputs.any fun i =>
      confirmedSpends.contains i.prevout || dead.contains i.prevout.txid
    dead := dead ++ (alive.filter isDead).map (·.tx.txid)
    alive := alive.filter (!isDead ·)
  return ((alive.flatMap (·.tx.outputs)).filterMap fun o =>
    if (w.ownerOf o.script).any (·.1 == kc) then some o.script else none).eraseDups

/-- Apply the answer of an indexer reporting chain `c` at `now` (`apply_update`): reveal up to a
full scan's last active index, then the transactions enter BDK's view and are indexed. -/
def applyUpdate (w : Wallet) (c : Chain) (now : Nat) (txs : List Tx) (evicted : List Txid := [])
    (lastActive : Option (KeychainKind × Nat) := none) : Wallet :=
  let w := match lastActive with
    | some (kc, i) => w.revealTo kc i
    | none => w
  let w := { w with bdk := w.bdk.applyFetched c now txs evicted }
  txs.foldl indexTx w

/-- A sync request for `spks`, expecting the transactions of `expected` for their scripts: the
history of each script, and the expected transactions missing from it, evicted. -/
def requestSpks (w : Wallet) (c : Chain) (now : Nat) (spks : List Script)
    (expected : List (Script × Txid)) : Wallet :=
  let hist := spks.map fun s => (s, c.historyOf s)
  let evicted := hist.flatMap fun (s, h) => (expected.filter (·.1 == s)).filterMap fun (_, t) =>
    if h.any (·.txid == t) then none else some t
  w.applyUpdate c now (hist.flatMap (·.2)).eraseDups evicted.eraseDups

/-- `sync_bdk_via_requests`: the request of `opts` answered by an indexer of protocol `p`
reporting chain `c` at `now`, applied to BDK's view; `watched` are the pending witness scripts a
colored fast sync queries. -/
def syncBdk (w : Wallet) (c : Chain) (p : IndexerProtocol) (now : Nat) (opts : SyncOptions)
    (watched : List (Script × WatchedScript)) : Wallet :=
  let kc := opts.keychain.kind
  match opts.strategy with
  | .fullScan =>
    let batch := if p == .esplora then indexerParallelRequests else 1
    let (txs, last) := c.fullScan (w.spk kc) batch
    w.applyUpdate c now txs (lastActive := last.map (kc, ·))
  | .fullSync =>
    w.requestSpks c now ((List.range (w.revealed kc)).map (w.spk kc)) (w.incomingUnconfirmed kc)
  | .fastSync =>
    let base := match opts.keychain with
      | .colored => watched.map (·.1) ++ w.unconfirmedColoredSpks
      | .vanilla l => w.fastSyncVanillaSpks l
    let expected := w.incomingUnconfirmed kc
    let spks := base ++ expected.map (·.1) ++ w.nonCanonicalSpks kc now
    w.requestSpks c now spks.eraseDups expected

/-! ## Bitcoin Core -/

/-- `is_tx_relevant`: `tx` pays a script BDK indexes or spends an output paying one, of a graph
transaction or of `batch`. -/
def isRelevant (w : Wallet) (batch : List Tx) (tx : Tx) : Bool :=
  let pays (o : TxOut) : Bool := (w.ownerOf o.script).isSome
  tx.outputs.any pays || tx.inputs.any fun i => (w.indexedTxout? i.prevout).isSome ||
    (batch.find? (·.txid == i.prevout.txid)).any fun t => (t.outputAt? i.prevout.vout).any pays

/-- `is_tx_or_conflict_relevant`: relevant, or in conflict with a relevant graph transaction. -/
def isRelevantOrConflict (w : Wallet) (batch : List Tx) (tx : Tx) : Bool :=
  w.isRelevant batch tx ||
    (w.bdk.conflicts tx).any fun t => (w.bdk.tx? t).any (w.isRelevant [] ·.tx)

/-- `apply_block_relevant` of block `b`: each transaction in order is indexed, then enters the
graph with the block if relevant or in conflict with a relevant one. -/
def applyBlockTxs (w : Wallet) (b : Block) : Wallet :=
  b.txs.foldl (fun w tx =>
    let w := w.indexTx tx
    if w.isRelevantOrConflict [] tx then { w with bdk := w.bdk.insert tx (anchor := some b.header) }
    else w) w

/-- `Emitter::next_block` to the node's tip, each block applied by `apply_block_connected_to`: its
header connected, then its transactions. -/
def applyBlocks (w : Wallet) (blocks : List Block) : Wallet :=
  blocks.foldl (fun w b => { w with bdk := w.bdk.connect b.header }.applyBlockTxs b) w

/-- The scripts of each keychain to the last revealed one plus the lookahead, which a block filter
pass matches (`unbounded_spk_iter`). -/
def filterSpks (w : Wallet) : List Script :=
  [KeychainKind.external, .internal].flatMap fun kc =>
    (List.range (w.revealed kc + bdkLookahead)).map (w.spk kc)

/-- `sync_block_filters` over `blocks` of `c`, at most `fuel` passes (`FilterIter`): each block's
header connects, and a block matching the pass's scripts is applied; a pass revealing scripts is
followed by another over the same blocks. -/
def filterPasses (w : Wallet) (c : Chain) (blocks : List Block) : Nat → Wallet
  | 0 => w
  | fuel + 1 =>
    let spks := w.filterSpks
    let w' := blocks.foldl (fun w b =>
      let w := { w with bdk := w.bdk.connect b.header }
      if c.filterMatches b spks then w.applyBlockTxs b else w) w
    if w'.coloredNext == w.coloredNext && w'.vanillaNext == w.vanillaNext then w'
    else w'.filterPasses c blocks fuel

/-- `Emitter::mempool` applied at `now`: every transaction of the node's mempool is indexed, and the
relevant ones, or in conflict with a relevant one, are seen at `now` (`apply_unconfirmed_txs`).
At the node's tip, the transactions of `expected` the mempool lacks are evicted at `now` if
canonical (`apply_evicted_txs`). -/
def applyMempool (w : Wallet) (c : Chain) (now : Nat) (expected : List Txid) : Wallet :=
  let w := c.mempool.foldl indexTx w
  let seen := c.mempool.filter (w.isRelevantOrConflict c.mempool)
  let w := seen.foldl (fun w tx => { w with bdk := w.bdk.insert tx (seen := some now) }) w
  let evicted := if !w.bdk.atTip c then [] else
    let canon := w.bdk.canonical.map (·.1.txid)
    expected.filter fun t => !c.mempool.any (·.txid == t) && canon.contains t
  evicted.foldl (fun w t => match w.bdk.tx? t with
    | some b => { w with bdk := w.bdk.insert b.tx (evicted := some now) }
    | none => w) w

/-- `sync_bdk_wallet` through session `s`, a Bitcoin Core node, whatever the sync's options: the
blocks above the local chain's point of agreement with the node's (with block filters, those
matching the wallet's scripts), then the mempool, expecting the wallet's unconfirmed transactions;
only BDK's view and the revealed scripts change. A node not answering fails it with
`IndexerError`'s text, or with block filters with its client's text alone (`bip158::Error`). -/
def syncNode (w : Wallet) (world : World) (s : IndexerSession) : Result Wallet := do
  let c ← match world.indexerNet.reach s with
    | .ok ix => pure ix.chain
    | .error e => throw (.indexer (if s.blockFilters then e else s.config.protocol.indexerError e))
  let expected := (w.canonicalTxs.filter (·.2.isNone)).map (·.1.txid)
  let blocks := c.blocks.filter (·.height > w.bdk.agreement c)
  -- every pass but the last reveals an index an output of `blocks` pays: `outs + 1` passes suffice
  let outs := (blocks.map fun b => (b.txs.map (·.outputs.length)).sum).sum
  let synced := if s.blockFilters then w.filterPasses c blocks (outs + 1) else w.applyBlocks blocks
  return w.keepBdk (synced.applyMempool c world.now expected)

/-- The BDK step of a sync through the session's indexer: a node's `sync_bdk_wallet`, else the
request of `opts` (`sync_bdk_via_requests`). -/
def syncSession (w : Wallet) (world : World) (opts : SyncOptions)
    (watched : List (Script × WatchedScript)) : Result Wallet :=
  match w.indexer.filter (·.config.protocol == .bitcoind) with
  | some s => w.syncNode world s
  | none => do
    let ix ← w.indexerView world
    return w.syncBdk ix.chain ix.protocol world.now opts watched

/-! ## Database TXOs -/

/-- `drop_db_txos_of_replaced_txs`: the unspent TXOs of a transaction BDK knows but no longer holds
as canonical go. One with receive colorings only is marked as not existing instead, one with any
other coloring stays; the script of a dropped TXO flagged as pending witness is watched again. -/
def dropReplacedTxos (w : Wallet) (watched : List (Script × WatchedScript)) :
    Wallet × List (Script × WatchedScript) :=
  let canon := w.canonicalTxs
  let replaced := w.db.txos.filter fun t => t.exists_ && !t.spent &&
    (w.bdk.tx? t.outpoint.txid).isSome && !canon.any (·.1.txid == t.outpoint.txid)
  replaced.foldl (fun (w, watched) t =>
    let db := w.db
    match (db.colorings.filter (·.txoIdx == t.idx)).map (·.type) with
    | [] =>
      let script := if t.pendingWitness then (w.bdk.txout? t.outpoint).map (·.script) else none
      let watched := match script with
        | some s => if watched.any (·.1 == s) then watched else watched ++ [(s, ⟨true, false⟩)]
        | none => watched
      let scripts := match script with
        | some s => addScript db.pendingWitnessScripts s
        | none => db.pendingWitnessScripts
      ({ w with db := { db with txos := db.txos.filter (·.idx != t.idx)
                                pendingWitnessScripts := scripts } }, watched)
    | types =>
      if types.all (· == .receive) then
        let gone (x : DbTxo) : DbTxo := if x.idx == t.idx then { x with exists_ := false } else x
        ({ w with db := { db with txos := db.txos.map gone } }, watched)
      else (w, watched)) (w, watched)

/-- `update_db_colored_txos_from_bdk`: register the colored outputs BDK lists (spent ones too with
`includeSpent`) the database does not hold as existing. An own output registered before its
broadcast only exists now; one paying a watched script is flagged as pending witness if its
receive is pending, and the script, unless shared, is no longer watched. -/
def updateDbColoredTxosFromBdk (w : Wallet) (includeSpent : Bool)
    (watched : List (Script × WatchedScript)) : Wallet :=
  let known := (w.db.txos.filter fun t => t.exists_ && (includeSpent || !t.spent)).map (·.outpoint)
  let received := (w.db.colorings.filter (·.type == .receive)).map (·.txoIdx)
  let own := (w.db.txos.filter fun t => !t.exists_ && !received.contains t.idx).map (·.outpoint)
  let outs := (if includeSpent then w.localOutputs else w.localUnspents).filter fun o =>
    o.keychain == .external && !known.contains o.outpoint
  let db := outs.foldl (fun db o =>
    let set (pw : Bool) (db : Db) : Db :=
      (db.setTxo o.outpoint o.txout.value.toNat (spent := o.isSpent) (pendingWitness := pw)).2
    match own.contains o.outpoint, watched.lookup o.txout.script with
    | false, some ws =>
      let scripts := if ws.shared then db.pendingWitnessScripts
        else db.pendingWitnessScripts.filter (· != o.txout.script)
      set ws.pending { db with pendingWitnessScripts := scripts }
    | _, _ => set false db) w.db
  { w with db }

/-! ## Syncs -/

/-- `sync_bdk_and_db_txos` through the session's indexer, failing when it does not answer: a
colored sync reconciles the pending witness scripts first; after BDK's view is synced it drops the
TXOs of replaced transactions and registers the new ones. -/
def syncBdkAndDbTxos (w : Wallet) (world : World) (opts : SyncOptions) (includeSpent : Bool) :
    Result Wallet := do
  match opts.keychain with
  | .colored =>
    let (w, watched) := w.reconcilePendingWitness world.now
    let (w, watched) := (← w.syncSession world opts watched).dropReplacedTxos watched
    return w.updateDbColoredTxosFromBdk includeSpent watched
  | .vanilla _ => w.syncSession world opts []

/-- `sync_wallet`: a multisig wallet reveals the indices its hub handed out first. -/
def syncWallet (w : Wallet) (world : World) (opts : SyncOptions) (includeSpent : Bool := false) :
    Result Wallet := do
  (← w.revealHubIndices world).syncBdkAndDbTxos world opts includeSpent

/-- A colored fast sync. -/
def fastSyncColored (w : Wallet) (world : World) : Result Wallet :=
  w.syncWallet world ⟨.colored, .fastSync⟩

/-- A vanilla fast sync with the session's lookback. -/
def fastSyncVanilla (w : Wallet) (world : World) : Result Wallet :=
  w.syncWallet world ⟨.vanilla w.vanillaSyncLookback, .fastSync⟩

/-- `sync`: the wallet must be online with `o`. -/
def sync (w : Wallet) (world : World) (o : Online) (opts : SyncOptions) : Result Wallet := do
  w.checkOnline o
  w.syncBdkAndDbTxos world opts false

/-- `sync_if_requested`: unless skipped, the wallet must be online with `online`, then a fast sync
of the keychain. -/
def syncIfRequested (w : Wallet) (world : World) (online : Option Online) (skipSync : Bool)
    (kc : KeychainKind) : Result Wallet := do
  if skipSync then return w
  let some o := online | throw .onlineNeeded
  w.checkOnline o
  match kc with
  | .external => w.fastSyncColored world
  | .internal => w.fastSyncVanilla world

/-- `get_btc_balance`: the colored, then the vanilla keychain synced unless skipped. -/
def getBtcBalance (w : Wallet) (world : World) (online : Option Online) (skipSync : Bool) :
    Result (Wallet × BtcBalance) := do
  let w ← w.syncIfRequested world online skipSync .external
  let w ← w.syncIfRequested world online skipSync .internal
  return (w, w.btcBalance)

/-- `list_unspents`: the colored, then the vanilla keychain synced unless skipped. -/
def listUnspentsWithSync (w : Wallet) (world : World) (online : Option Online)
    (settledOnly skipSync : Bool) : Result (Wallet × List Unspent) := do
  let w ← w.syncIfRequested world online skipSync .external
  let w ← w.syncIfRequested world online skipSync .internal
  return (w, w.listUnspents settledOnly (some world.now))

/-- `list_transactions`: the colored, then the vanilla keychain synced unless skipped. -/
def listTransactionsWithSync (w : Wallet) (world : World) (online : Option Online)
    (skipSync : Bool) : Result (Wallet × List Transaction) := do
  let w ← w.syncIfRequested world online skipSync .external
  let w ← w.syncIfRequested world online skipSync .internal
  return (w, ← w.listTransactions)

/-- `broadcast_signed_tx` once the transaction is broadcast: BDK applies it, seen at `now`; the
colored outputs BDK lists and the database does not hold as existing are registered; the TXOs it
spends are spent and their colored reservations go. -/
def afterBroadcast (w : Wallet) (tx : Tx) (now : Nat) : Wallet :=
  let w := { w with bdk := w.bdk.insert tx (seen := some now) }.indexTx tx
  let (w, watched) := w.reconcilePendingWitness now
  let w := w.updateDbColoredTxosFromBdk false watched
  let spend (t : DbTxo) : DbTxo := if tx.spends t.outpoint then { t with spent := true } else t
  { w with db := { w.db with
    txos := w.db.txos.map spend
    reserved := w.db.reserved.filter fun r => !(r.forColored.isSome && tx.spends r.outpoint) } }

/-! ## Going online -/

/-- The handle of a new session at `now`: a fresh one, never the current session's. -/
def freshOnlineId (current : Option Nat) (now : Nat) : Nat :=
  match current with
  | some id => max now (id + 1)
  | none => now

/-- `go_online`: online with the same indexer config, the handle stays: the proxy keys and the EVM
chains are checked, then the options replace the session's. Offline or with another indexer, a
session with a new handle: the proxy keys, the indexer connected (`IndexerNet.connect`), the EVM
chains; a failure keeps the old session. Unless skipped, the consistency check follows: a colored
then a vanilla full scan through the session's indexer, after which every unspent existing TXO
must be one of BDK's unspent outputs or an input of an outgoing transfer waiting for its
counterparty (not for a multisig wallet, which skips both), and every `media` row's file must be
in the media directory. A failed check keeps the
session and BDK's view, the database changes of its syncs roll back. -/
def goOnline (w : Wallet) (world : World) (skipConsistencyCheck : Bool := false)
    (evmChains : List (Nat × Evm.EvmChain) := []) (proxyAuthKeys : List (String × String) := [])
    (vanillaSyncLookback : Nat := 20) (failedWitnessReceiveGraceSecs : Nat := 604800)
    (indexer : IndexerConfig := defaultIndexer) : Wallet × Online × Result Unit :=
  let current : Online := ⟨w.onlineId.getD 0⟩
  let same := w.onlineId.isSome && w.indexer.map (·.config) == some indexer
  let session : Result (IndexerSession × List (String × ProxyCrypto.SecretKey) ×
      List (Nat × Evm.EvmChain)) := do
    let keys ← parseProxyAuthKeys proxyAuthKeys
    let s ← match w.indexer, same with
      | some s, true => pure s
      | _, _ => world.indexerNet.connect indexer w.chainNet
    let chains ← Evm.checkEvmChains world.evmNet (w.data.supportedSchemas.contains .bfa) evmChains
    return (s, keys, chains)
  match session with
  | .error e => (w, current, .error e)
  | .ok (s, keys, chains) =>
  let o : Online := if same then current else ⟨freshOnlineId w.onlineId world.now⟩
  let w := { w with onlineId := some o.id, indexer := some s, evmChains := chains
                    proxyAuthKeys := keys, vanillaSyncLookback, failedWitnessReceiveGraceSecs }
  if skipConsistencyCheck then (w, o, .ok ()) else
  -- a multisig wallet runs no UTXO check (`wallet_specific_consistency_checks`)
  let scanned := if w.isMultisig then .ok w else do
    let c ← w.syncBdkAndDbTxos world ⟨.colored, .fullScan⟩ false
    c.syncBdkAndDbTxos world ⟨.vanilla vanillaSyncLookback, .fullScan⟩ false
  match scanned with
  | .error e => (w, o, .error e)
  | .ok synced =>
  let utxos := synced.localUnspents.map (·.outpoint)
  let waiting := (synced.db.batchTransfers.filter fun b =>
    !b.incoming && b.status == .waitingCounterparty).filterMap (·.txid)
  let spentByOwn := (synced.canonicalTxs.filter (waiting.contains ·.1.txid)).flatMap
    fun (tx, _) => tx.inputs.map (·.prevout)
  let diff := if w.isMultisig then [] else synced.db.txos.filter fun t =>
    !t.spent && t.exists_ && !utxos.contains t.outpoint && !spentByOwn.contains t.outpoint
  -- the outpoints' texts in `Debug` form, in the database's order (rgb-lib's: its hash set's)
  let listed := ", ".intercalate (diff.map fun t => s!"\"{t.outpoint}\"")
  if !diff.isEmpty then (w.keepBdk synced, o,
    .error (.inconsistency s!"spent bitcoins with another wallet: [{listed}]"))
  -- every media the database knows is a file of the media directory
  else if synced.db.media.any fun m => !world.fs.exists_ (Backup.join w.mediaDir m.digest) then
    (w.keepBdk synced, o,
      .error (.inconsistency "DB media do not match with the ones stored in media directory"))
  else (synced, o, .ok ())

end Wallet

end Rgb.Lib
