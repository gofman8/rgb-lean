import Rgb.Lib.Backup
import Rgb.Lib.Evm
import Rgb.Lib.Keys
import Rgb.Lib.SchemaMap
import Rgb.Lib.Proxy
import Rgb.Lib.Recipient
import Rgb.Invoice.Invoice
import Rgb.Ops.Stock
import Rgb.Bitcoin.Psbt

/-!
# The rgb-lib wallet

A wallet owns two keychains: the *colored* keychain, whose outputs may hold RGB
allocations (each known output is a `txo` row), and the *vanilla* keychain, which
holds bitcoin only. The wallet keeps the database of operations and the stash.
It must be the only instance using its keys: the UTXO set is checked against the
chain when going online.

The world the wallet acts in is a simulated chain, a clock, the EVM nodes at
their RPC URLs, the RGB proxies at their HTTP URLs and the files each wallet keeps
in its data directory. Addresses are deterministic scripts derived from the master
fingerprint, keychain and index.
-/

namespace Rgb.Lib

/-- What a recipient keeps with a consignment downloaded from a proxy
(`ReceivedConsignmentMeta`). -/
structure ReceivedInfo where
  /-- The recipient proxy it came from. -/
  proxyUrl : Option String
  transferId : Option String
  /-- HTTP URL of the sender proxy, where the ACK goes. -/
  senderTransportEndpoint : String
  senderPubkey : String
  consignmentHash : String
  batch : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A consignment downloaded from a recipient proxy and decrypted (`rcv_compose.rgb`), with what
is saved along with it. -/
structure Download where
  file : ProxyCrypto.Payload
  info : ReceivedInfo
  deriving DecidableEq, Repr, Inhabited

/-- Files a wallet keeps in its data directory: a failed step, whose database changes roll back,
leaves them. -/
structure WalletFiles where
  /-- Consignments downloaded from recipient proxies, by transfer index. -/
  downloads : List (Nat × Download) := []
  /-- Transactions released to the wallet as a recipient, by transfer index (`rcv_signed.tx`). -/
  releasedTxs : List (Nat × Tx) := []
  deriving Repr, Inhabited

/-- The handle `go_online` returns; it must match the wallet's online session. -/
structure Online where
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The main transition of an operation (`MainTransition`). -/
inductive MainTransition where
  | transfer
  | inflate
  /-- Burn `amount`, with an optional reason. -/
  | burn (amount : Nat) (reason : Option Bytes)
  | link (linkedTo : String)
  /-- A mint whose lock has to be included before bridge block `beforeBlock`. -/
  | mint (beforeBlock : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The kind the operation's asset transfers record (`transition_type`). -/
def MainTransition.kind : MainTransition → TypeOfTransition
  | .transfer => .transfer
  | .inflate => .inflate
  | .burn .. => .burn
  | .link _ => .link
  | .mint _ => .mint

/-- An outgoing operation prepared by a `_begin` (the `transfers/<txid>` directory with its
`transfer_data.txt`). -/
structure PendingOp where
  txid : Txid
  /-- Unsigned witness transaction (the PSBT). -/
  tx : Tx
  /-- Present for RGB operations. -/
  fascia : Option Fascia := none
  main : MainTransition := .transfer
  donation : Bool := false
  minConfirmations : Nat := 1
  expiration : Option Nat := none
  /-- Consignment per asset, written at `_end`. -/
  consignments : List (String × Consignment) := []
  /-- Recipients per asset, in asset id order: one entry per asset of the operation. -/
  recipients : List (String × List LocalRecipient) := []
  /-- Where proxy recipients post their ACK (`rpc://` text, as given). -/
  senderTransportEndpoint : Option String := none
  /-- Seed of the operation key; none for an operation with no counterparty. -/
  operationSecretKey : Option String := none
  createdAt : Nat := 0
  /-- Allocations each asset's transitions spend, by outpoint (`assignments_spent`). -/
  spent : List (String × Outpoint × Assignment) := []
  /-- Each asset's change by destination, `none` the bitcoin change (`change_destinations`). -/
  changes : List (String × Assignment × Option Outpoint) := []
  /-- Allocations moved along by transitions of their own, from and to (`extra_allocations`). -/
  extra : List (String × Outpoint × Assignment × Option Outpoint) := []
  /-- The bitcoin change output: its vout and sats (`btc_change`). -/
  btcChange : Option (Nat × Nat) := none
  deriving Repr, Inhabited

/-- The kind of the operation's main transition. -/
def PendingOp.kind (op : PendingOp) : TypeOfTransition := op.main.kind

/-- A consignment received for a pending receive, validated (`rcv_compose.valid.rgb`). -/
structure Received where
  batchIdx : Nat
  consignment : Consignment
  /-- Its validation status, kept with it until it is accepted. -/
  status : Status
  deriving Repr, Inhabited

structure Wallet where
  data : WalletData
  keys : SinglesigKeys
  db : Db := {}
  stock : Stock := {}
  coloredNext : Nat := 0
  vanillaNext : Nat := 0
  onlineId : Option Nat := none
  pending : List PendingOp := []
  inbox : List Received := []
  /-- EVM chains checked when going online (`evm_chains`). -/
  evmChains : List (Nat × Evm.EvmChain) := []
  /-- Proxy authentication keys of the online session, by proxy URL (`proxy_auth_keys`). -/
  proxyAuthKeys : List (String × ProxyCrypto.SecretKey) := []
  /-- Operation keys generated so far. -/
  operationKeys : Nat := 0
  /-- Mints this wallet checked as their recipient, by transfer index (`rcv_mint.json`). -/
  receivedMints : List (Nat × Evm.ReceivedMint) := []
  /-- Mint locks a received consignment waits for, by transfer index
  (`rcv_compose.mint_locks.json`). -/
  mintLocks : List (Nat × Evm.PendingMintLocks) := []
  /-- `accepts_received_mints`: this singlesig wallet does; a multisig wallet refuses mints. -/
  acceptsReceivedMints : Bool := true
  /-- Proxy releases run once the changes of the operation are saved (`on_commit`): the proxy
  URL, the transfer id, the recipient key and whether the transfer is deleted. -/
  releases : List (String × String × ProxyCrypto.SecretKey × Bool) := []
  /-- Most transport endpoints of an invoice or a recipient (`max_transport_endpoints`); rgb-lib's
  tests raise it (`mock_max_transport_endpoints`). -/
  maxTransportEndpoints : Nat := Rgb.Lib.maxTransportEndpoints
  deriving Repr, Inhabited

/-- What wallet operations act on: the chain, the time, the EVM chain behind each RPC URL, the
RGB proxy behind each HTTP URL, the files of each wallet and the file system of the wallet
directories. -/
structure World where
  chain : Chain
  now : Nat
  evm : List (String × Evm.EvmLedger) := []
  /-- The proxy answering at each HTTP URL; a call to any other URL gets no answer. -/
  proxies : List (String × Proxy.Server) := []
  /-- The files of each wallet, by its data directory (its master fingerprint). -/
  files : List (String × WalletFiles) := []
  /-- Files and directories by path, with the wallet directories open wallets hold. -/
  fs : Backup.Fs := {}
  /-- Wallet database snapshots: a database file holds the index of one (`Lib.Lifecycle`). -/
  databases : List Wallet := []
  /-- The HTTP status and body each reject list URL serves; any other URL gets no answer. -/
  rejectListServers : List (String × Nat × String) := []
  deriving Repr, Inhabited

/-- The node answering at each URL: the honest node of its ledger; nothing answers elsewhere. -/
def World.evmNet (w : World) : Evm.EvmNet := fun url =>
  match w.evm.lookup url with
  | some l => l.node
  | none => .unreachable

/-- Add a proxy, answering at its URL. -/
def World.withProxy (w : World) (s : Proxy.Server) : World :=
  { w with proxies := w.proxies ++ [(s.url, s)] }

/-- Serve `body` with HTTP `status` at the reject list URL `url`, replacing what it served. -/
def World.withRejectList (w : World) (url : String) (body : String) (status : Nat := 200) :
    World :=
  let others := w.rejectListServers.filter (·.1 != url)
  { w with rejectListServers := others ++ [(url, status, body)] }

/-- What each reject list URL answers: its status and body, or why the request failed. -/
def World.rejectListWeb (w : World) (url : String) : Except String (Nat × String) :=
  match w.rejectListServers.lookup url with
  | some r => .ok r
  | none => .error s!"error sending request for url ({url})"

/-- The files of the wallet whose data directory is `dir`. -/
def World.filesOf (w : World) (dir : String) : WalletFiles := (w.files.lookup dir).getD {}

/-- Replace the files of the wallet whose data directory is `dir`. -/
def World.setFiles (w : World) (dir : String) (f : WalletFiles) : World :=
  { w with files := (w.files.filter (·.1 != dir)) ++ [(dir, f)] }

/-- The world at time `t`, not before now: every proxy's clock moves with it. -/
def World.setTime (w : World) (t : Nat) : World :=
  { w with now := t, proxies := w.proxies.map fun (u, s) => (u, s.tick (t - s.now)) }

namespace Wallet

def fingerprint (w : Wallet) : String := w.keys.masterFingerprint

/-! ## Keychains and addresses -/

def script (w : Wallet) (keychain : String) (i : Nat) : Script :=
  match w.keys.witnessVersion with
  | .taproot => .p2tr (Digest.of "address" [encode w.fingerprint, encode keychain, encode i])
  | .segwitV0 => .p2wpkh s!"{w.fingerprint}/{keychain}/{i}"

def coloredScript (w : Wallet) (i : Nat) : Script := w.script "colored" i
def vanillaScript (w : Wallet) (i : Nat) : Script := w.script "vanilla" i

def isColored (w : Wallet) (s : Script) : Bool :=
  (List.range (w.coloredNext + indexerStopGap)).any fun i => w.coloredScript i == s

def isVanilla (w : Wallet) (s : Script) : Bool :=
  (List.range (w.vanillaNext + indexerStopGap)).any fun i => w.vanillaScript i == s

/-- A script of either keychain of the wallet (BDK's `is_mine`). -/
def isMine (w : Wallet) (s : Script) : Bool := w.isVanilla s || w.isColored s

/-- Derivation index of a colored script of the wallet. -/
def coloredIndex? (w : Wallet) (s : Script) : Option Nat :=
  (List.range (w.coloredNext + indexerStopGap)).find? (w.coloredScript · == s)

/-- Derivation index of a vanilla script of the wallet. -/
def vanillaIndex? (w : Wallet) (s : Script) : Option Nat :=
  (List.range (w.vanillaNext + indexerStopGap)).find? (w.vanillaScript · == s)

/-- A new colored address, or colored #0 when colored reuse is on (`get_output_address`). -/
def coloredOutputAddress (w : Wallet) : Script × Wallet :=
  if w.data.addressReuseColoredAuto then (w.coloredScript 0, { w with coloredNext := max w.coloredNext 1 })
  else (w.coloredScript w.coloredNext, { w with coloredNext := w.coloredNext + 1 })

/-- A new colored address, never #0 when colored reuse is on (witness receives). -/
def newColoredAddress (w : Wallet) : Script × Wallet :=
  let w := if w.data.addressReuseColoredAuto then { w with coloredNext := max w.coloredNext 1 } else w
  (w.coloredScript w.coloredNext, { w with coloredNext := w.coloredNext + 1 })

/-- A vanilla address: #0 with vanilla reuse, else the next one (`get_output_address`). -/
def vanillaAddress (w : Wallet) : Script × Wallet :=
  if w.data.addressReuseVanilla then (w.vanillaScript 0, { w with vanillaNext := max w.vanillaNext 1 })
  else (w.vanillaScript w.vanillaNext, { w with vanillaNext := w.vanillaNext + 1 })

/-- `update_backup_info`: an operation changed the wallet at `now`, so an older backup misses it. -/
def updateBackupInfo (w : Wallet) (now : Nat) : Wallet :=
  let info := { w.db.backupInfo with lastOperationTimestamp := now }
  { w with db := { w.db with backupInfo := info } }

/-- `get_address`: a vanilla address (`vanillaAddress`); a backup becomes required. -/
def getAddress (w : Wallet) (now : Nat) : Script × Wallet :=
  let (s, w) := w.vanillaAddress
  (s, w.updateBackupInfo now)

/-! ## Creation and going online -/

/-- Create a wallet (`Wallet::new`): the key checks, a positive allocation cap, at
least one schema, and no IFA/BFA on mainnet unless reckless schemas are allowed. The
stash imports the supported schemas. -/
def create (data : WalletData) (keys : SinglesigKeys) : Result Wallet := do
  let _ ← keys.buildDescriptors data.bitcoinNetwork
  if data.maxAllocationsPerUtxo == 0 then throw .noMaxAllocationsPerUtxo
  if data.supportedSchemas.isEmpty then throw .noSupportedSchemas
  if data.bitcoinNetwork == .mainnet && !data.allowRecklessSchemas then
    if let some s := data.supportedSchemas.find? (!·.allowedOnMainnet) then
      throw (.cannotUseSchemaOnMainnet s)
  let stock := data.supportedSchemas.foldl (fun st s => st.importSchema s.rules) ({} : Stock)
  return { data, keys, stock }

def chainNet (w : Wallet) : ChainNet := w.data.bitcoinNetwork.chainNet

/-- An `Online` handle must be this wallet's current session (`check_online`). -/
def checkOnline (w : Wallet) (o : Online) : Result Unit :=
  match w.onlineId with
  | none => .error .offline
  | some id => if id == o.id then .ok () else .error .cannotChangeOnline

/-- Whether the wallet made transaction `t`: an outgoing operation's or a vanilla one's. -/
def ownTx (w : Wallet) (t : Txid) : Bool :=
  w.db.batchTransfers.any (fun b => !b.incoming && b.txid == some t) ||
    w.db.walletTransactions.any (·.txid == t)

/-- `bdk_dropped_tx`: the chain no longer holds transaction `t`, replaced or evicted before
confirming; the wallet's own transactions stay, as BDK keeps them. -/
def droppedTx (w : Wallet) (c : Chain) (t : Txid) : Bool := (c.findTx? t).isNone && !w.ownTx t

/-- An output BDK lists as unspent: unspent on the chain, or an output of the wallet's own
transaction the chain does not hold (BDK keeps it), not spent on the chain. -/
def bdkUnspent (w : Wallet) (c : Chain) (o : Outpoint) : Bool :=
  c.isUnspent o || (w.ownTx o.txid && (c.findTx? o.txid).isNone && (c.spender? o).isNone)

/-- `drop_db_txos_of_replaced_txs`: the unspent TXOs of dropped transactions go, as their outputs
do not exist; one with receive colorings only is marked as not existing instead, one with any
other coloring stays. The model flags only a receive's own output as pending witness, which has
a receive coloring, so no script is watched again. -/
def dropReplacedTxos (w : Wallet) (c : Chain) : Wallet :=
  let keep (t : DbTxo) : Option DbTxo :=
    if !t.exists_ || t.spent || !w.droppedTx c t.outpoint.txid then some t else
    match (w.db.colorings.filter (·.txoIdx == t.idx)).map (·.type) with
    | [] => none
    | types => if types.all (· == .receive) then some { t with exists_ := false } else some t
  { w with db := { w.db with txos := w.db.txos.filterMap keep } }

/-- Register the unspent colored outputs the chain shows (`sync_wallet` of the colored keychain
without spent outputs, `list_unspent`), after dropping the TXOs of dropped transactions. -/
def sync (w : Wallet) (c : Chain) : Wallet :=
  let w := w.dropReplacedTxos c
  let outs := c.allTxs.flatMap fun tx => tx.outputs.zipIdx.filterMap fun (o, i) =>
    if w.isColored o.script && c.isUnspent (tx.outpoint i) then some (tx.outpoint i, o.value.toNat)
    else none
  let db := outs.foldl (fun db (op, v) =>
    let known := db.txos.any fun t => t.outpoint == op && t.exists_
    if known then db else (db.setTxo op v).2) w.db
  { w with db }

/-- Unspent vanilla outputs, as the BDK view of the chain shows them. -/
def vanillaUtxos (w : Wallet) (c : Chain) : List (Outpoint × Nat) :=
  c.allTxs.flatMap fun tx => tx.outputs.zipIdx.filterMap fun (o, i) =>
    let op := tx.outpoint i
    if w.isVanilla o.script && c.isUnspent op then some (op, o.value.toNat) else none

/-- Vanilla UTXOs BDK's coin selection may spend: mature and not reserved by a pending vanilla
transaction. -/
def selectableVanilla (w : Wallet) (c : Chain) : List (Outpoint × Nat) :=
  (w.vanillaUtxos c).filter fun (o, _) => c.isMature o && !w.db.reservedVanilla.contains o

/-- `parse_proxy_auth_keys`: each key under its endpoint's proxy URL. A seed must be hex of
32 bytes; two endpoints of one URL are refused. -/
def parseProxyAuthKeys (keys : List (String × String)) :
    Result (List (String × ProxyCrypto.SecretKey)) := do
  let mut out : List (String × ProxyCrypto.SecretKey) := []
  for (endpoint, seed) in keys do
    let url := (← TransportEndpoint.new endpoint).endpoint
    let some b := (Hex.toBytes? seed).filter (·.length == 32)
      | throw (.invalidProxyAuthKey
          s!"expected a hex-encoded 32-byte Ed25519 seed for endpoint {endpoint}")
    if out.any (·.1 == url) then
      throw (.duplicateProxyAuthKey
        s!"endpoint {endpoint} resolves to a proxy URL ({url}) already covered by another entry")
    out := out ++ [(url, ⟨Hex.ofBytes b⟩)]
  return out

/-- `go_online`: proxy keys, EVM chains, the session (one indexer: an existing id stays), then the
consistency check; a failed check keeps the session and rolls back what its sync added. -/
def goOnline (w : Wallet) (world : World) (skipConsistencyCheck : Bool := false)
    (evmChains : List (Nat × Evm.EvmChain) := []) (proxyAuthKeys : List (String × String) := []) :
    Wallet × Online × Result Unit :=
  match parseProxyAuthKeys proxyAuthKeys with
  | .error e => (w, ⟨w.onlineId.getD 0⟩, .error e)
  | .ok keys =>
  match Evm.checkEvmChains world.evmNet (w.data.supportedSchemas.contains .bfa) evmChains with
  | .error e => (w, ⟨w.onlineId.getD 0⟩, .error e)
  | .ok chains =>
  let o : Online := ⟨w.onlineId.getD world.now⟩
  let w := { w with onlineId := some o.id, evmChains := chains, proxyAuthKeys := keys }
  if skipConsistencyCheck then (w, o, .ok ()) else
  let synced := w.sync world.chain
  let ownWaiting := synced.db.batchTransfers.filter fun b =>
    !b.incoming && b.status == .waitingCounterparty
  let spentByOwn (op : Outpoint) : Bool := ownWaiting.any fun b =>
    b.txid.any fun t => (synced.pending.find? (·.txid == t)).any (·.tx.spends op)
  let diff := synced.db.txos.filter fun t =>
    !t.spent && t.exists_ && !synced.bdkUnspent world.chain t.outpoint && !spentByOwn t.outpoint
  if diff.isEmpty then (synced, o, .ok ())
  else
    (w, o, .error (.inconsistency s!"spent bitcoins with another wallet: {diff.map (·.outpoint)}"))

/-- A fresh operation key (`gen_ed25519`); its seed names the wallet, the time and a counter. -/
def newOperationKey (w : Wallet) (now : Nat) : ProxyCrypto.SecretKey × Wallet :=
  (⟨s!"{w.fingerprint}/op/{now}/{w.operationKeys}"⟩,
    { w with operationKeys := w.operationKeys + 1 })

/-- EVM RPC URLs by chain id (`evm_rpc_urls`). -/
def evmRpcUrls (w : Wallet) : Evm.EvmRpcUrls := w.evmChains.map fun (id, c) => (id, c.rpcUrl)

/-! ## Allocations and slots -/

/-- Effective allocation cap of a UTXO. -/
def maxUtxoAllocations (w : Wallet) : Nat := w.data.allocationCap

/-- Unspent TXOs with their allocations and unpaid blind receives; `now` tells which reusable
invoices are live (without it every one is). -/
def unspents (w : Wallet) (now : Option Nat := none) :
    List (DbTxo × List LocalRgbAllocation × Nat) :=
  (w.db.txos.filter (!·.spent)).map fun t =>
    (t, w.db.allocationsOn t, w.db.pendingBlinded t now)

/-- UTXOs that can take new allocations (`get_available_allocations`): existing,
not pending a witness receive, not excluded, at most `max` allocations and unpaid
receives (default: room for one more), and not being spent by a pending send. -/
def availableAllocations (w : Wallet) (exclude : List Outpoint) (max? : Option Nat := none)
    (now : Option Nat := none) : List (DbTxo × List LocalRgbAllocation × Nat) :=
  let max := max?.getD (w.maxUtxoAllocations - 1)
  ((w.unspents now).map fun (t, allocs, pb) => (t, allocs.filter (·.status != .failed), pb)).filter
    fun (t, allocs, pb) =>
      t.exists_ && !t.pendingWitness && !exclude.contains t.outpoint && allocs.length + pb ≤ max &&
      !(allocs.any fun a => !a.incoming && (a.status == .initiated || a.status == .waitingCounterparty))

/-- Pick a UTXO for a new allocation (`get_utxo`): fewest allocations first; a
receive prefers a UTXO with pending incoming state, an issuance one without. -/
def getUtxo (w : Wallet) (exclude : List Outpoint) (pendingOperation : Bool)
    (max? : Option Nat := none) (now : Option Nat := none) : Result DbTxo :=
  let cands := (w.availableAllocations (exclude ++ w.db.reservedColored) max? now).mergeSort
    fun a b => a.2.1.length + a.2.2 ≤ b.2.1.length + b.2.2
  match cands with
  | [] => .error .insufficientAllocationSlots
  | first :: _ =>
    if first.2.1.isEmpty || cands.length == 1 then .ok first.1
    else
      let pref := cands.find? fun (_, allocs, _) =>
        if pendingOperation then allocs.any LocalRgbAllocation.future else !(allocs.any LocalRgbAllocation.future)
      .ok ((pref.getD first).1)

/-! ## Balances -/

/-- Balance of a known asset (`DbTxn::get_asset_balance`): settled, future and spendable, each
capped at `u64::MAX`. -/
def balanceOf (w : Wallet) (assetId : String) (now : Option Nat := none) : Balance :=
  let all := w.db.txos.map fun t => (t, w.db.allocationsOn t, w.db.pendingBlinded t now)
  let mine (a : LocalRgbAllocation) : Bool := a.assetId == some assetId
  let amt (a : LocalRgbAllocation) : Nat := a.assignment.mainAmount
  let allocs := all.flatMap fun (_, l, _) => l.filter mine
  let settled := (allocs.filter LocalRgbAllocation.settled |>.map amt).sum
  let pendingIn := (allocs.filter (fun a => !a.txoSpent && a.incoming && a.status.isPending) |>.map amt).sum
  let witnessPending := (w.db.transfers.filter fun t =>
      (match t.recipientType with | some (.witness _) => true | _ => false) &&
      (w.db.batchOfAssetTransfer? t.assetTransferIdx).any (fun b => b.incoming && b.status == .waitingConfirmations) &&
      (w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)).any (·.assetId == some assetId)).map
    fun t => (t.requestedAssignment.map Assignment.mainAmount).getD 0
  let pendingOut := (allocs.filter (fun a => !a.incoming && a.status.isPending) |>.map amt).sum
  let future := settled + pendingIn + witnessPending.sum - pendingOut
  let unspendableUtxo (t : DbTxo) (l : List LocalRgbAllocation) (pb : Nat) : Bool :=
    (!t.spent && ((l.any fun a => (!a.incoming && a.status != .failed) || (a.incoming && a.status.isPending)) || pb > 0)) ||
    (t.spent && l.any fun a => !a.incoming && a.status == .waitingConfirmations)
  let unspendable := (all.filter (fun (t, l, pb) => unspendableUtxo t l pb)).map fun (_, l, _) =>
    ((l.filter fun a => mine a && a.settled).map amt).sum
  let cap (n : Nat) : Nat := min n Bound.u64
  ⟨cap settled, cap future, cap (settled - unspendable.sum)⟩

/-- Bitcoin balance per keychain (`get_btc_balance`): settled = confirmed and mature, future = all,
spendable = future minus immature coinbase outputs, and on the vanilla keychain minus the outputs
reserved by pending vanilla operations. -/
def btcBalance (w : Wallet) (c : Chain) : BtcBalance :=
  let van := w.vanillaUtxos c
  let reserved := w.db.reservedVanilla
  let col := (w.db.txos.filter fun t => !t.spent && c.isUnspent t.outpoint).map fun t => (t.outpoint, t.btcAmount)
  let sum (l : List (Outpoint × Nat)) : Nat := (l.map (·.2)).sum
  let bal (l : List (Outpoint × Nat)) (res : List Outpoint) : Balance :=
    ⟨sum (l.filter fun (o, _) => c.confirmations o.txid > 0 && c.isMature o), sum l,
     sum l - sum (l.filter (!c.isMature ·.1)) - sum (l.filter (res.contains ·.1))⟩
  ⟨bal van reserved, bal col []⟩

/-! ## Views -/

def asset? (w : Wallet) (id : String) : Result DbAsset :=
  match w.db.asset? id with
  | some a => .ok a
  | none => .error (.assetNotFound id)

/-- `get_asset_balance`: the asset must be known (`check_asset_exists`), then `balanceOf`. -/
def assetBalance (w : Wallet) (assetId : String) (now : Option Nat := none) : Result Balance := do
  let _ ← w.asset? assetId
  return w.balanceOf assetId now

/-- `list_unspents`: the colored TXOs not spent, or spent by a transfer waiting for confirmations,
with their settled or future allocations (only the settled ones with `settledOnly`), a spent one
only with some; then the vanilla UTXOs. A derivation index is given when the chain knows the
output's transaction; `now` tells which reusable invoices are live. -/
def listUnspents (w : Wallet) (c : Chain) (settledOnly : Bool := false)
    (now : Option Nat := none) : List Unspent :=
  let waiting := (w.db.assetTransfers.filter fun a =>
    (w.db.batch? a.batchTransferIdx).any (·.status == .waitingConfirmations)).map (·.idx)
  let almostSpent := (w.db.colorings.filter (waiting.contains ·.assetTransferIdx)).map (·.txoIdx)
  let colored := (w.db.txos.filter fun t => !t.spent || almostSpent.contains t.idx).filterMap
    fun t =>
      let allocs := (w.db.allocationsOn t).filter fun a => a.settled || a.future
      let index := (c.output? t.outpoint).bind (w.coloredIndex? ·.script)
      if allocs.isEmpty && t.spent then none
      else some ⟨{ outpoint := t.outpoint, btcAmount := t.btcAmount, colorable := true
                   exists_ := t.exists_, derivationIndex := index },
        (allocs.filter fun a => !settledOnly || a.settled).map
          fun a => ⟨a.assetId, a.assignment, a.settled⟩,
        w.db.pendingBlinded t now⟩
  colored ++ (w.vanillaUtxos c).map fun (op, v) =>
    ⟨{ outpoint := op, btcAmount := v, colorable := false, exists_ := true
       derivationIndex := (c.output? op).bind (w.vanillaIndex? ·.script) }, [], 0⟩

/-- `list_transactions`: the chain's transactions paying or spending the wallet's scripts, newest
first: the mempool's from the last, then each block's from the highest block, a block's
transactions from the last. The type is the first that matches: a drain, a create-UTXOs, the TXID
of a batch transfer (an incoming one too), a send-BTC, else incoming. A coinbase pays no fee. -/
def listTransactions (w : Wallet) (c : Chain) : List Transaction :=
  let spent (o : Outpoint) : Option Nat :=
    (c.output? o).bind fun out => if w.isMine out.script then some out.value.toNat else none
  let rows (t : WalletTransactionType) : List Txid :=
    (w.db.walletTransactions.filter (·.type == t)).map (·.txid)
  let batchTxids := w.db.batchTransfers.filterMap (·.txid)
  let kind (t : Txid) : TransactionType :=
    if (rows .drain).contains t then .drain
    else if (rows .createUtxos).contains t then .createUtxos
    else if batchTxids.contains t then .rgbSend
    else if (rows .sendBtc).contains t then .sendBtc
    else .incoming
  let newest : List (Tx × Option BlockTime) := c.mempool.reverse.map (·, none) ++
    c.blocks.reverse.flatMap fun b => b.txs.reverse.map (·, some ⟨b.height, b.timestamp⟩)
  newest.filterMap fun (tx, time) =>
    let sentSats := tx.inputs.filterMap (spent ·.prevout)
    let ownOuts := tx.outputs.filter (w.isMine ·.script)
    if sentSats.isEmpty && ownOuts.isEmpty then none
    else some { transactionType := kind tx.txid, txid := tx.txid
                received := (ownOuts.map (·.value.toNat)).sum, sent := sentSats.sum
                fee := if tx.isCoinbase then 0 else c.inputValue tx - tx.totalOut
                confirmationTime := time }

/-- `psbt_signature_count`: the ECDSA and taproot script-path signatures of every input, refused
past the `u16` bound. -/
def psbtSignatureCount (p : Psbt) : Result Nat :=
  let n := (p.inputs.map fun i => i.partialSigs.length + i.tapScriptSigs.length).sum
  if n > Bound.u16 then .error .tooManySignaturesInPsbt else .ok n

/-- `inspect_psbt` (a parsed PSBT, or the text of its parse error): every input must carry the
output it spends, in input order; outputs with their address (none for `OP_RETURN`), script and
amount; whether the wallet owns each; the totals, fee, signature count and size. -/
def inspectPsbt (w : Wallet) (psbt : Except String Psbt) : Result PsbtInspection := do
  let p ← psbt.mapError .invalidPsbt
  let mut inputs : List PsbtInputInfo := []
  for (pin, i) in p.inputs.zip p.tx.inputs do
    let some u := pin.witnessUtxo | throw (.psbtInspection "cannot inspect non-segwit PSBT")
    inputs := inputs ++ [⟨i.prevout, u.value.toNat, w.isMine u.script⟩]
  let outputs := p.tx.outputs.map fun o =>
    { address := if o.script.isOpReturn then none else o.script.address? w.data.bitcoinNetwork
      scriptPubkeyHex := o.script.hex, amountSat := o.value.toNat
      isOpReturn := o.script.isOpReturn, isMine := w.isMine o.script : PsbtOutputInfo }
  let totalIn := (inputs.map (·.amountSat)).sum
  let totalOut := (outputs.map (·.amountSat)).sum
  return { txid := p.tx.txid, inputs, outputs, totalInputSat := totalIn, totalOutputSat := totalOut
           feeSat := totalIn - totalOut, signatureCount := ← psbtSignatureCount p
           sizeVbytes := p.tx.vsize }

/-- Kind of a transfer as `list_transfers` shows it: an incoming one by its recipient type, an
outgoing one by the transition its operation recorded. -/
def transferKind (w : Wallet) (t : DbTransfer) : TransferKind :=
  let at_ := w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)
  match at_.bind fun a => w.db.batch? a.batchTransferIdx with
  | none => .send
  | some b =>
    if b.incoming then
      match t.recipientType with
      | some (.blind _) => .receiveBlind
      | some (.witness _) => .receiveWitness
      | none => if t.recipientId.isNone then .issuance else .send
    else match at_.bind (·.transitionType) with
      | some .inflate => .inflation
      | some .burn => .burn
      | some .link => .link
      | some .mint => .mint
      | _ => .send

/-- An asset as `list_assets` shows it, with its balance as of `now`. -/
def assetInfo (w : Wallet) (a : DbAsset) (now : Option Nat := none) : AssetInfo :=
  { assetId := a.id, schema := a.schema, ticker := a.ticker, name := a.name, details := a.details
    precision := a.precision, issuedSupply := a.initialSupply, maxSupply := a.maxSupply.getD a.initialSupply
    knownCirculatingSupply := a.knownCirculatingSupply.getD a.initialSupply, timestamp := a.timestamp
    addedAt := a.addedAt, balance := w.balanceOf a.id now, rejectList := a.rejectList
    bridgeLocation := a.bridgeLocation, linkedFromContract := a.linkedFromContract
    linkedToContract := a.linkedToContract }

/-- Assets of the requested schemas (all when none is given), with their balances as of `now`
(`list_assets`): one list per schema, in `AssetSchema.all` order, whatever order or repetition
the request has. -/
def listAssets (w : Wallet) (schemas : List AssetSchema := []) (now : Option Nat := none) :
    List AssetInfo :=
  let ss := if schemas.isEmpty then AssetSchema.all else AssetSchema.all.filter schemas.contains
  ss.flatMap fun s => (w.db.assets.filter (·.schema == s)).map (w.assetInfo · now)

/-- Transfers as `list_transfers` shows them, by transfer index: those of user-driven asset
transfers the filter matches, in the scope's batches. A filter's asset must be known; an unknown
batch index is refused, an unknown TXID gives no transfer. -/
def listTransfers (w : Wallet) (filter : AssetFilter) (scope : TransferScope := .all) :
    Result (List TransferView) := do
  if let .id x := filter then
    let _ ← w.asset? x
  let batches ← match scope with
    | .all => pure none
    | .txid t => pure (some ((w.db.batchTransfers.filter (·.txid.map toString == some t)).map
        (·.idx)))
    | .batchTransfer i =>
      if (w.db.batch? i).isNone then throw (.batchTransferNotFound i) else pure (some [i])
  return (w.db.transfers.filterMap fun t =>
    (w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)).bind fun a =>
      if !filter.admits a.assetId || !a.userDriven ||
        !(batches.all (·.contains a.batchTransferIdx)) then none else
      (w.db.batch? a.batchTransferIdx).map fun b =>
        let colorings := w.db.coloringsOf a.idx
        -- the TXOs of the change colorings, by index, each once
        let changeTxos := ((colorings.filter (·.type == .change)).filterMap
          (w.db.txoByIdx? ·.txoIdx)).mergeSort (·.idx ≤ ·.idx)
        { idx := t.idx, batchTransferIdx := b.idx, createdAt := b.createdAt, updatedAt := b.updatedAt
          status := b.status, requestedAssignment := t.requestedAssignment
          assignments := (colorings.filter (·.type != .input)).map (·.assignment)
          kind := w.transferKind t, txid := b.txid, recipientId := t.recipientId
          receiveUtxo := match t.recipientType with
            | some (.blind o) => some o
            | some (.witness (some v)) => b.txid.map (⟨·, v⟩)
            | _ => none
          changeUtxos := changeTxos.eraseDups.map (·.outpoint)
          expirationTimestamp := b.expiration, receiveAmountPolicy := t.receiveAmountPolicy })

/-- Status of every transfer of an asset, by batch index. -/
def transferStatuses (w : Wallet) (assetId : String) : List (Nat × TransferStatus × TransferKind) :=
  (w.db.transfers.filterMap fun t =>
    (w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)).bind fun a =>
      if a.assetId == some assetId && a.userDriven then
        (w.db.batch? a.batchTransferIdx).map fun b => (b.idx, b.status, w.transferKind t)
      else none)

end Wallet

end Rgb.Lib
