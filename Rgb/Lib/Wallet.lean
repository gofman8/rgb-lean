import Rgb.Lib.Backup
import Rgb.Lib.Bdk
import Rgb.Lib.Evm
import Rgb.Lib.Indexer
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
  /-- Scripts revealed on the colored keychain (BDK's last revealed index plus one). -/
  coloredNext : Nat := 0
  /-- Scripts revealed on the vanilla keychain. -/
  vanillaNext : Nat := 0
  /-- BDK's view of the chain, which syncs and the wallet's broadcasts change. -/
  bdk : BdkView := {}
  onlineId : Option Nat := none
  /-- The indexer of the online session. -/
  indexer : Option IndexerSession := none
  /-- Vanilla scripts a fast sync checks before the last used one (`vanilla_sync_lookback`). -/
  vanillaSyncLookback : Nat := 0
  /-- How long a failed witness receive's script stays watched
  (`failed_witness_receive_grace_secs`). -/
  failedWitnessReceiveGraceSecs : Nat := 0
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
  /-- The indexer answering at each URL, rgb-lib's test Electrum server by default. -/
  indexers : List (String × IndexerServer) := [(defaultIndexerUrl, .electrs .bitcoinRegtest)]
  deriving Repr, Inhabited

/-- The node answering at each URL: the honest node of its ledger; nothing answers elsewhere. -/
def World.evmNet (w : World) : Evm.EvmNet := fun url =>
  match w.evm.lookup url with
  | some l => l.node
  | none => .unreachable

/-- The indexers of the world, over its chain. -/
def World.indexerNet (w : World) : IndexerNet := ⟨w.indexers, w.chain⟩

/-- Serve `s` at `url`, replacing what answered there. -/
def World.withIndexer (w : World) (url : String) (s : IndexerServer) : World :=
  { w with indexers := (w.indexers.filter (·.1 != url)) ++ [(url, s)] }

/-- Nothing answers at `url` any more. -/
def World.dropIndexer (w : World) (url : String) : World :=
  { w with indexers := w.indexers.filter (·.1 != url) }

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

/-- The script at index `i` of a keychain. -/
def spk (w : Wallet) : KeychainKind → Nat → Script
  | .external => w.coloredScript
  | .internal => w.vanillaScript

/-- Scripts revealed on a keychain. -/
def revealed (w : Wallet) : KeychainKind → Nat
  | .external => w.coloredNext
  | .internal => w.vanillaNext

/-- The keychain and index of a script BDK indexes: revealed or within the lookahead past the last
revealed one, colored first (`index_of_spk`). -/
def ownerOf (w : Wallet) (s : Script) : Option (KeychainKind × Nat) :=
  [KeychainKind.external, .internal].findSome? fun kc =>
    ((List.range (w.revealed kc + bdkLookahead)).find? (w.spk kc · == s)).map (kc, ·)

def isColored (w : Wallet) (s : Script) : Bool := (w.ownerOf s).any (·.1 == .external)

def isVanilla (w : Wallet) (s : Script) : Bool := (w.ownerOf s).any (·.1 == .internal)

/-- Reveal a keychain up to index `i` (`reveal_to_target`). -/
def revealTo (w : Wallet) (kc : KeychainKind) (i : Nat) : Wallet :=
  match kc with
  | .external => { w with coloredNext := max w.coloredNext (i + 1) }
  | .internal => { w with vanillaNext := max w.vanillaNext (i + 1) }

/-- Index a transaction entering BDK's graph: an output paying a script within the lookahead
reveals its keychain up to it. -/
def indexTx (w : Wallet) (tx : Tx) : Wallet :=
  tx.outputs.foldl (fun w o => match w.ownerOf o.script with
    | some (kc, i) => w.revealTo kc i
    | none => w) w

/-- An output of a graph transaction paying a script BDK indexes (`spk_index().txout`). -/
def indexedTxout? (w : Wallet) (o : Outpoint) : Option (KeychainKind × Nat × TxOut) :=
  (w.bdk.txout? o).bind fun out => (w.ownerOf out.script).map fun (kc, i) => (kc, i, out)

/-- The highest index of a keychain an output of BDK's graph pays (`last_used_index`). -/
def lastUsedIndex (w : Wallet) (kc : KeychainKind) : Option Nat :=
  (w.bdk.txs.flatMap fun b => b.tx.outputs.filterMap fun o =>
    (w.ownerOf o.script).bind fun (k, i) => if k == kc then some i else none).max?

/-- Outputs of BDK's canonical transactions paying the wallet (`list_output`). -/
def localOutputs (w : Wallet) : List LocalOutput := w.bdk.outputs w.ownerOf

/-- Unspent outputs of BDK's canonical transactions paying the wallet (`list_unspent`). -/
def localUnspents (w : Wallet) : List LocalOutput := w.localOutputs.filter (!·.isSpent)

/-- BDK's canonical transactions relevant to the wallet, with the height each is confirmed at
(`transactions`): paying one of its scripts or spending an output that pays one. -/
def canonicalTxs (w : Wallet) : List (Tx × Option BlockHeader) :=
  w.bdk.canonical.filter fun (tx, _) =>
    tx.outputs.any (w.ownerOf ·.script |>.isSome) ||
      tx.inputs.any (w.indexedTxout? ·.prevout |>.isSome)

/-- `w` with the BDK view and revealed scripts of `other`, which BDK keeps in memory when the
database changes of an operation roll back. -/
def keepBdk (w other : Wallet) : Wallet :=
  { w with bdk := other.bdk, coloredNext := other.coloredNext, vanillaNext := other.vanillaNext }

/-- The contracts of the wallet's stash. -/
def knownContracts (w : Wallet) : List ContractId := w.stock.geneses.map (·.contractId)

/-- A script of either keychain of the wallet (BDK's `is_mine`). -/
def isMine (w : Wallet) (s : Script) : Bool := (w.ownerOf s).isSome

/-- Derivation index of a colored script of the wallet. -/
def coloredIndex? (w : Wallet) (s : Script) : Option Nat :=
  (w.ownerOf s).bind fun (kc, i) => if kc == .external then some i else none

/-- Derivation index of a vanilla script of the wallet. -/
def vanillaIndex? (w : Wallet) (s : Script) : Option Nat :=
  (w.ownerOf s).bind fun (kc, i) => if kc == .internal then some i else none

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

/-- The indexer of the wallet's session; an offline wallet has none. -/
def indexerView (w : Wallet) (world : World) : Result IndexerView :=
  match w.indexer with
  | some s => world.indexerNet.view s
  | none => .error .offline

/-- An `Online` handle must be this wallet's current session (`check_online`). -/
def checkOnline (w : Wallet) (o : Online) : Result Unit :=
  match w.onlineId with
  | none => .error .offline
  | some id => if id == o.id then .ok () else .error .cannotChangeOnline

/-- Vanilla UTXOs BDK's coin selection may spend: mature and not reserved by a pending vanilla
transaction; in the order of the blocks confirming them, the unconfirmed last (BDK shuffles
them). -/
def selectableVanilla (w : Wallet) : List (Outpoint × Nat) :=
  let height (u : LocalOutput) : Nat := u.confirmedAt.getD (w.bdk.tip + 1)
  ((w.localUnspents.filter fun u => u.keychain == .internal && u.mature &&
    !w.db.reservedVanilla.contains u.outpoint).mergeSort fun a b => height a ≤ height b).map
    fun u => (u.outpoint, u.txout.value.toNat)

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

/-- Bitcoin balance per keychain over BDK's unspent outputs (`get_btc_balance`): settled =
confirmed and mature, future = all, spendable = future minus immature coinbase outputs, and on the
vanilla keychain minus the outputs reserved by pending vanilla operations. -/
def btcBalance (w : Wallet) : BtcBalance :=
  let bal (kc : KeychainKind) (res : List Outpoint) : Balance :=
    let l := w.localUnspents.filter (·.keychain == kc)
    let sum (l : List LocalOutput) : Nat := (l.map (·.txout.value.toNat)).sum
    ⟨sum (l.filter fun u => u.confirmedAt.isSome && u.mature), sum l,
     sum l - sum (l.filter (!·.mature)) - sum (l.filter (res.contains ·.outpoint))⟩
  ⟨bal .internal w.db.reservedVanilla, bal .external []⟩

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
only with some; then BDK's unspent vanilla outputs. A colored TXO's derivation index is given when
BDK's index holds its output; `now` tells which reusable invoices are live. -/
def listUnspents (w : Wallet) (settledOnly : Bool := false) (now : Option Nat := none) :
    List Unspent :=
  let waiting := (w.db.assetTransfers.filter fun a =>
    (w.db.batch? a.batchTransferIdx).any (·.status == .waitingConfirmations)).map (·.idx)
  let almostSpent := (w.db.colorings.filter (waiting.contains ·.assetTransferIdx)).map (·.txoIdx)
  let colored := (w.db.txos.filter fun t => !t.spent || almostSpent.contains t.idx).filterMap
    fun t =>
      let allocs := (w.db.allocationsOn t).filter fun a => a.settled || a.future
      let index := (w.indexedTxout? t.outpoint).bind fun (kc, i, _) =>
        if kc == .external then some i else none
      if allocs.isEmpty && t.spent then none
      else some ⟨{ outpoint := t.outpoint, btcAmount := t.btcAmount, colorable := true
                   exists_ := t.exists_, derivationIndex := index },
        (allocs.filter fun a => !settledOnly || a.settled).map
          fun a => ⟨a.assetId, a.assignment, a.settled⟩,
        w.db.pendingBlinded t now⟩
  colored ++ (w.localUnspents.filter (·.keychain == .internal)).map fun o =>
    ⟨{ outpoint := o.outpoint, btcAmount := o.txout.value.toNat, colorable := false
       exists_ := true, derivationIndex := some o.index }, [], 0⟩

/-- `a` goes before `b` in a descending lexicographic order. -/
def lexGe : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => true
  | x :: xs, y :: ys => x > y || (x == y && lexGe xs ys)

/-- `list_transactions`: BDK's canonical transactions of the wallet, newest position first: the
unconfirmed ones (those never seen first), by when first then last seen, then the confirmed ones
by block, one block's in the canonical order. The type is the first that matches: a drain, a
create-UTXOs, the TXID of a batch transfer (an incoming one too), a send-BTC, else incoming. Sent
and received are the sats of the wallet's outputs it spends and pays (`sent_and_received`), the
fee is computed from the outputs it spends (a funding transaction without inputs pays none). -/
def listTransactions (w : Wallet) : List Transaction :=
  let rows (t : WalletTransactionType) : List Txid :=
    (w.db.walletTransactions.filter (·.type == t)).map (·.txid)
  let batchTxids := w.db.batchTransfers.filterMap (·.txid)
  let kind (t : Txid) : TransactionType :=
    if (rows .drain).contains t then .drain
    else if (rows .createUtxos).contains t then .createUtxos
    else if batchTxids.contains t then .rgbSend
    else if (rows .sendBtc).contains t then .sendBtc
    else .incoming
  let opt (o : Option Nat) : List Nat := [if o.isNone then 1 else 0, o.getD 0]
  let key (x : Tx × Option BlockHeader) : List Nat := match x.2 with
    | some b => [0, b.height]
    | none =>
      let seen := (w.bdk.tx? x.1.txid).map fun b => (b.firstSeen, b.lastSeen)
      1 :: opt (seen.bind (·.1)) ++ opt (seen.bind (·.2))
  (w.canonicalTxs.mergeSort fun a b => lexGe (key a) (key b)).map fun (tx, h) =>
    let sent := (tx.inputs.filterMap fun i => (w.indexedTxout? i.prevout).map (·.2.2)).map
      (·.value.toNat)
    let received := (tx.outputs.filter (w.ownerOf ·.script |>.isSome)).map (·.value.toNat)
    { transactionType := kind tx.txid, txid := tx.txid, received := received.sum
      sent := sent.sum, fee := (w.bdk.fee? tx).getD 0
      confirmationTime := h.map fun b => ⟨b.height, b.time⟩ }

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
