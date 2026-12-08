import Rgb.Lib.Backup
import Rgb.Lib.Bdk
import Rgb.Lib.Evm
import Rgb.Lib.Indexer
import Rgb.Lib.Keys
import Rgb.Lib.Hub
import Rgb.Lib.SchemaMap
import Rgb.Lib.Proxy
import Rgb.Lib.Recipient
import Rgb.Lib.TransferData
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
  /-- Consignments handed over out of band, copied to their receive's path, by transfer index
  (`rcv_compose.rgb`). -/
  provided : List (Nat × Consignment) := []
  /-- The consignments each operation wrote, by txid, then asset (`consignment_out` in the
  operation's directory). -/
  sent : List (Txid × List (String × Consignment)) := []
  /-- Ids of the hub files a multisig wallet's `hub_ops` cache holds. -/
  hubOps : List String := []
  /-- Mints this wallet checked as their recipient, by transfer index (`rcv_mint.json`). -/
  receivedMints : List (Nat × Evm.ReceivedMint) := []
  deriving Repr, Inhabited

/-- The consignments the operation of `txid` wrote, by asset. -/
def WalletFiles.sentConsignments (f : WalletFiles) (txid : Txid) : List (String × Consignment) :=
  (f.sent.lookup txid).getD []

/-- The consignment the operation of `txid` wrote for `assetId`. -/
def WalletFiles.sentConsignmentAt? (f : WalletFiles) (assetId : String) (txid : Txid) :
    Option Consignment :=
  (f.sentConsignments txid).lookup assetId

/-- The files with the consignments the operation of `txid` writes, over those it wrote. -/
def WalletFiles.writeSent (f : WalletFiles) (txid : Txid) (cons : List (String × Consignment)) :
    WalletFiles :=
  { f with sent := (f.sent.filter (·.1 != txid)) ++ [(txid, cons)] }

/-- The handle `go_online` returns; it must match the wallet's online session. -/
structure Online where
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A consignment received for a pending receive, validated (`rcv_compose.valid.rgb`). -/
structure Received where
  batchIdx : Nat
  consignment : Consignment
  /-- Its validation status, kept with it until it is accepted. -/
  status : Status
  deriving Repr, Inhabited

/-- The keys of a wallet: a singlesig wallet's, or a multisig wallet's group keys with the
descriptors `MultisigWallet::new` built from them. -/
inductive WalletKeys where
  | singlesig (k : SinglesigKeys)
  | multisig (k : MultisigKeys) (descriptors : WalletDescriptors)
  deriving DecidableEq, Repr, Inhabited

namespace WalletKeys

/-- What names the wallet directory and seeds the wallet's scripts: the master fingerprint, or
the directory name of a multisig wallet's descriptors, the same for every cosigner. -/
def masterFingerprint : WalletKeys → String
  | .singlesig k => k.masterFingerprint
  | .multisig _ d => d.multisigDirName

/-- A multisig wallet's descriptors are taproot. -/
def witnessVersion : WalletKeys → WitnessVersion
  | .singlesig k => k.witnessVersion
  | .multisig .. => .taproot

/-- A multisig wallet holds no private key: it signs nothing. -/
def watchOnly : WalletKeys → Bool
  | .singlesig k => k.watchOnly
  | .multisig .. => true

/-- The keychain of the vanilla side; a multisig wallet's scripts are named by the default one. -/
def vanillaKeychain : WalletKeys → Nat
  | .singlesig k => k.vanillaKeychain
  | .multisig .. => keychainBtc

/-- The keys without the mnemonic, as the database keeps them. -/
def withoutMnemonic : WalletKeys → WalletKeys
  | .singlesig k => .singlesig { k with mnemonic := none }
  | k => k

/-- The keys of a singlesig wallet. -/
def singlesig? : WalletKeys → Option SinglesigKeys
  | .singlesig k => some k
  | .multisig .. => none

/-- The group keys of a multisig wallet. -/
def multisig? : WalletKeys → Option MultisigKeys
  | .multisig k _ => some k
  | .singlesig _ => none

end WalletKeys

instance : Coe SinglesigKeys WalletKeys := ⟨.singlesig⟩

/-- A multisig wallet's session with its hub (`MultisigHubClient`, `OnlineData.user_role`): the
hub URL, the user its token names and the role the hub gave. -/
structure HubSession where
  url : String
  user : Multisig.HubUser
  role : Multisig.UserRole
  deriving DecidableEq, Repr, Inhabited

structure Wallet where
  data : WalletData
  keys : WalletKeys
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
  /-- A multisig wallet's hub session, set by its `go_online`. -/
  hub : Option HubSession := none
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
  /-- The files of each wallet, by its wallet directory (`Wallet.walletDir`). -/
  files : List (String × WalletFiles) := []
  /-- The wallet files each backup holds, by its path, with the wallet directory's name. -/
  backupFiles : List (String × String × WalletFiles) := []
  /-- Files and directories by path, with the wallet directories open wallets hold. -/
  fs : Backup.Fs := {}
  /-- Wallet database snapshots: a database file holds the index of one (`Lib.Lifecycle`). -/
  databases : List Wallet := []
  /-- The HTTP status and body each reject list URL serves; any other URL gets no answer. -/
  rejectListServers : List (String × Nat × String) := []
  /-- Wallet directories whose database refuses every statement, with sea-orm's error text. -/
  brokenDatabases : List (String × String) := []
  /-- reqwest's error text when it cannot build an HTTP client (`ClientBuilder::build`): every
  proxy, EVM, reject list and multisig hub client rgb-lib builds fails. -/
  clientBuildError : Option String := none
  /-- The indexer answering at each URL, rgb-lib's test Electrum server by default. -/
  indexers : List (String × IndexerServer) := [(defaultIndexerUrl, .electrs .bitcoinRegtest)]
  /-- The multisig hubs, by their URL. -/
  hubs : List (String × Multisig.Hub) := []
  deriving Repr, Inhabited

/-- The EVM client built for each URL: none when no HTTP client can be built, else the honest
node of its ledger; nothing answers elsewhere. -/
def World.evmNet (w : World) : Evm.EvmNet := fun url =>
  match w.clientBuildError, w.evm.lookup url with
  | some e, _ => .error (.restClientBuild e)
  | none, some l => .ok l.node
  | none, none => .ok .unreachable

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

/-- What each reject list URL answers through the client built for it: none when no HTTP client
can be built, else its status and body, or why the request failed. -/
def World.rejectListWeb (w : World) (url : String) : Except Error (Nat × String) :=
  match w.clientBuildError, w.rejectListServers.lookup url with
  | some e, _ => .error (.restClientBuild e)
  | none, some r => .ok r
  | none, none => .error (.rejectListService s!"error sending request for url ({url})")

/-- The files of the wallet whose wallet directory is `dir`. -/
def World.filesOf (w : World) (dir : String) : WalletFiles := (w.files.lookup dir).getD {}

/-- Replace the files of the wallet whose wallet directory is `dir`. -/
def World.setFiles (w : World) (dir : String) (f : WalletFiles) : World :=
  { w with files := (w.files.filter (·.1 != dir)) ++ [(dir, f)] }

/-- The world at time `t`, not before now: every proxy's clock moves with it. -/
def World.setTime (w : World) (t : Nat) : World :=
  { w with now := t, proxies := w.proxies.map fun (u, s) => (u, s.tick (t - s.now)) }

/-! ## Address strings -/

/-- Where an address is valid: a segwit one on the networks of its prefix, a base58 one on
mainnet or on all the others (`NetworkKind`). -/
inductive AddressNet where
  | hrp (hrp : String)
  | kind (main : Bool)
  deriving DecidableEq, Repr

/-- `is_valid_for_network`. -/
def AddressNet.validFor : AddressNet → BitcoinNetwork → Bool
  | .hrp h, n => h == n.hrp
  | .kind main, n => main == n.isMainKind

/-- `Address::from_str` on the model's address text, with the text of its error. Segwit text is
a prefix, a kind and a payload that decode (a key's name, the hex of a taproot digest's text),
the prefix a known one (`UnknownHrp`). Any other text is read as base58, which the model writes
as hex with no checksum: at most 50 bytes, not empty (too short for a checksum), hex, 21 bytes, a
known version byte. Gives where the address is valid and its script. -/
def parseAddress (s : String) : Except String (AddressNet × Script) :=
  let segwit : Option (String × Script) := match s.splitOn ":" with
    | [hrp, kind, payload] => match kind, digestOfHex? payload with
      | "wpkh", _ => if payload.isEmpty then none else some (hrp, .p2wpkh payload)
      | "tr", some d => some (hrp, .p2tr d)
      | _, _ => none
    | _ => none
  match segwit with
  | some (hrp, script) =>
    if ["bc", "tb", "bcrt"].contains hrp then .ok (.hrp hrp, script)
    else .error "tried to parse an unknown hrp"
  | none =>
    if s.utf8ByteSize > 50 then .error "legacy address base58 string"
    else if s.isEmpty then .error "base58 error"
    else match Hex.toBytes? s with
      | none => .error "base58 error"
      | some data =>
        let (p, hash) := (data.headD 0, data.drop 1)
        let ext (kind : String) : Script := .other (kind ++ ":" ++ Hex.ofBytes hash)
        let parsed := [(false, true), (false, false), (true, true), (true, false)].find?
          fun (sh, main) => legacyPrefix sh main == p
        match data.length == 21, parsed with
        | false, _ => .error "legacy address base58 data"
        | true, some (sh, main) => .ok (.kind main, ext (if sh then "sh" else "pkh"))
        | true, none => .error "legacy address base58 prefix"

/-- `parse_address_str`: an address, then one of the network (`require_network`). -/
def parseAddressStr (address : String) (network : BitcoinNetwork) : Result Script := do
  let (net, script) ← (parseAddress address).mapError .invalidAddress
  if !net.validFor network then throw (.invalidAddress "belongs to another network")
  return script

/-- A bitcoin address of a network (`Address`). -/
structure Address where
  addressString : String
  bitcoinNetwork : BitcoinNetwork
  deriving DecidableEq, Repr, Inhabited

/-- `Address::new`: the text must be an address of the network. -/
def Address.new (addressString : String) (bitcoinNetwork : BitcoinNetwork) : Result Address := do
  discard (parseAddressStr addressString bitcoinNetwork)
  return ⟨addressString, bitcoinNetwork⟩

/-- `BitcoinNetwork::from_str`: a network's name, in any case. -/
def BitcoinNetwork.ofStr (s : String) : Result BitcoinNetwork :=
  match s.toLower with
  | "mainnet" | "bitcoin" => .ok .mainnet
  | "testnet" | "testnet3" => .ok .testnet
  | "testnet4" => .ok .testnet4
  | "regtest" => .ok .regtest
  | "signet" => .ok .signet
  | "signetcustom" => .ok .signetCustom
  | _ => .error (.invalidBitcoinNetwork s)

/-- The taproot script, or key, of index `i` of a keychain named `keychain` under `seed`: a
fingerprint, or a multisig wallet's directory name. -/
def taprootScript (seed keychain : String) (i : Nat) : Script :=
  .p2tr (Digest.of "address" [encode seed, encode keychain, encode i])

namespace Wallet

def fingerprint (w : Wallet) : String := w.keys.masterFingerprint

/-- `get_descriptors`: built again from the keys, which built them when the wallet was created
(rgb-lib's `expect` on that); a multisig wallet's are the ones `MultisigWallet::new` built. -/
def getDescriptors (w : Wallet) : WalletDescriptors :=
  match w.keys with
  | .singlesig k => ((k.buildDescriptors w.data.bitcoinNetwork).toOption.map (·.1)).getD default
  | .multisig _ d => d

/-! ## Wallet directory -/

/-- The wallet directory: the data directory, canonical, and the master fingerprint
(`get_wallet_dir`). -/
def walletDir (w : Wallet) : String := Backup.join (Backup.norm w.data.dataDir) w.fingerprint

/-- The directory of the wallet's media files (`media_dir`). -/
def mediaDir (w : Wallet) : String := Backup.join w.walletDir mediaDirName

/-- A recipient id as a directory name (`normalize_recipient_id`). -/
def normalizeRecipientId (r : String) : String := r.replace ":" "_"

/-- The directory of an operation, by TXID, or of a receive (`get_transfer_dir`). -/
def transferDir (w : Wallet) (name : String) : String :=
  Backup.join (Backup.join w.walletDir transfersDir) name

/-- The consignment an operation writes for an asset (`send_consignment_path`). -/
def sendConsignmentPath (w : Wallet) (assetId : String) (txid : Txid) : String :=
  Backup.join (Backup.join (w.transferDir (toString txid)) (assetId.replace assetIdPrefix ""))
    consignmentFile

/-- A receive's directory: its own, else the one named after its recipient id
(`get_receive_dir`). -/
def receiveDirPath (w : Wallet) (t : DbTransfer) : String :=
  w.transferDir (t.receiveDir.getD (normalizeRecipientId (t.recipientId.getD "")))

/-- The consignment a receive gets (`get_receive_consignment_path`). -/
def receiveConsignmentPath (w : Wallet) (t : DbTransfer) : String :=
  Backup.join (w.receiveDirPath t) consignmentRcvFile

/-- An issued or imported asset's contract (`get_issue_consignment_path`). -/
def issueConsignmentPath (w : Wallet) (assetId : String) : String :=
  Backup.join (Backup.join w.walletDir assetsDir) s!"{assetId}.{rgbBinExtension}"

/-- The unsigned PSBT an operation's begin writes. -/
def unsignedPsbtPath (w : Wallet) (txid : Txid) : String :=
  Backup.join (w.transferDir (toString txid)) unsignedPsbtFile

/-- The fascia an operation's begin writes (`FASCIA_FILE`). -/
def fasciaPath (w : Wallet) (txid : Txid) : String :=
  Backup.join (w.transferDir (toString txid)) fasciaFile

/-- The operation of `txid` its directory holds, as its begin prepared it. -/
def operation? (w : Wallet) (txid : Txid) : Option PendingOp := w.pending.find? (·.txid == txid)

/-- The directory of the operation of `txid` holds its unsigned PSBT: every begin writes it. -/
def psbtOnDisk (w : Wallet) (txid : Txid) : Bool := w.pending.any (·.txid == txid)

/-- A received consignment is at `path`: one downloaded or handed over out of band for a
transfer whose receive path it is. -/
def receivedAt (w : Wallet) (files : WalletFiles) (path : String) : Bool :=
  (files.downloads.map (·.1) ++ files.provided.map (·.1)).any fun ti =>
    (w.db.transfers.find? (·.idx == ti)).any (w.receiveConsignmentPath · == path)

/-! ## Keychains and addresses -/

def script (w : Wallet) (keychain : String) (i : Nat) : Script :=
  match w.keys.witnessVersion with
  | .taproot => taprootScript w.fingerprint keychain i
  | .segwitV0 => .p2wpkh s!"{w.fingerprint}/{keychain}/{i}"

/-- The name of a vanilla keychain: `vanilla` for the default one, `vanilla/k` for keychain `k`. -/
def vanillaKeychainName (k : Nat) : String :=
  if k == keychainBtc then "vanilla" else s!"vanilla/{k}"

def coloredScript (w : Wallet) (i : Nat) : Script := w.script "colored" i
def vanillaScript (w : Wallet) (i : Nat) : Script :=
  w.script (vanillaKeychainName w.keys.vanillaKeychain) i

/-- The address text of a script on the wallet's network. -/
def addressOf (w : Wallet) (s : Script) : String := (s.address? w.data.bitcoinNetwork).getD ""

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

/-- `get_address`: the text of a vanilla address (`vanillaAddress`); a backup becomes required. -/
def getAddress (w : Wallet) (now : Nat) : String × Wallet :=
  let (s, w') := w.vanillaAddress
  (w.addressOf s, w'.updateBackupInfo now)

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
  return { data, keys := .singlesig keys, stock }

/-- Whether the wallet is a multisig wallet (`MultisigWallet`). -/
def isMultisig (w : Wallet) : Bool := w.keys.multisig?.isSome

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

/-- Whether BDK's coin selection, building a version 2 transaction, may spend `u` (`filter_utxos`):
mature, and confirmed or of a transaction of another version than 3 (BIP 431's TRUC). -/
def selectable (w : Wallet) (u : LocalOutput) : Bool :=
  u.mature && (u.confirmedAt.isSome || (w.bdk.tx? u.outpoint.txid).all (·.tx.version != 3))

/-- Vanilla UTXOs BDK's coin selection may spend: `selectable` and not reserved by a pending
vanilla transaction; in the order of the blocks confirming them, the unconfirmed last (BDK
shuffles them). -/
def selectableVanilla (w : Wallet) : List (Outpoint × Nat) :=
  let height (u : LocalOutput) : Nat := u.confirmedAt.getD (w.bdk.tip + 1)
  ((w.localUnspents.filter fun u => u.keychain == .internal && w.selectable u &&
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

/-- The sums `DbTxn::get_asset_balance` takes over the allocations of an asset, uncapped: settled,
pending incoming (with the amounts witness receives waiting for confirmations request), pending
outgoing, and the settled allocations on UTXOs that pending transfers or unpaid receives hold. -/
structure BalanceSums where
  settled : Nat
  pendingIncoming : Nat
  pendingOutgoing : Nat
  unspendable : Nat
  deriving Repr, Inhabited

/-- Whether an outpoint's settled allocations cannot be spent: unspent with an outgoing transfer
not failed, a pending incoming one or an unpaid receive, or spent by a transfer waiting for
confirmations. -/
def unspendableUtxo (t : DbTxo) (l : List LocalRgbAllocation) (pb : Nat) : Bool :=
  (!t.spent && ((l.any fun a => (!a.incoming && a.status != .failed) ||
    (a.incoming && a.status.isPending)) || pb > 0)) ||
  (t.spent && l.any fun a => !a.incoming && a.status == .waitingConfirmations)

/-- The settled amount of asset `assetId` among allocations `l`. -/
def settledAmount (assetId : String) (l : List LocalRgbAllocation) : Nat :=
  ((l.filter fun a => a.assetId == some assetId && a.settled).map (·.assignment.mainAmount)).sum

/-- The balance sums of an asset (`DbTxn::get_asset_balance`). -/
def balanceSums (w : Wallet) (assetId : String) (now : Option Nat := none) : BalanceSums :=
  let all := w.db.txos.map fun t => (t, w.db.allocationsOn t, w.db.pendingBlinded t now)
  let mine (a : LocalRgbAllocation) : Bool := a.assetId == some assetId
  let amt (a : LocalRgbAllocation) : Nat := a.assignment.mainAmount
  let allocs := all.flatMap fun (_, l, _) => l.filter mine
  let pendingIn :=
    (allocs.filter (fun a => !a.txoSpent && a.incoming && a.status.isPending) |>.map amt).sum
  let witnessPending := (w.db.transfers.filter fun t =>
      (match t.recipientType with | some (.witness _) => true | _ => false) &&
      (w.db.batchOfAssetTransfer? t.assetTransferIdx).any
        (fun b => b.incoming && b.status == .waitingConfirmations) &&
      (w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)).any
        (·.assetId == some assetId)).map
    fun t => (t.requestedAssignment.map Assignment.mainAmount).getD 0
  { settled := (all.map fun (_, l, _) => settledAmount assetId l).sum
    pendingIncoming := pendingIn + witnessPending.sum
    pendingOutgoing := (allocs.filter (fun a => !a.incoming && a.status.isPending) |>.map amt).sum
    unspendable := ((all.filter fun (t, l, pb) => unspendableUtxo t l pb).map
      fun (_, l, _) => settledAmount assetId l).sum }

/-- Balance of a known asset (`DbTxn::get_asset_balance`): settled, future and spendable, each
capped at `u64::MAX`; rgb-lib panics where pending outgoing exceeds settled and pending incoming
(`assetBalance`) or unspendable exceeds settled, which never happens (`Properties.Invariants`). -/
def balanceOf (w : Wallet) (assetId : String) (now : Option Nat := none) : Balance :=
  let s := w.balanceSums assetId now
  let cap (n : Nat) : Nat := min n Bound.u64
  ⟨cap s.settled, cap (s.settled + s.pendingIncoming - s.pendingOutgoing),
   cap (s.settled - s.unspendable)⟩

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

/-- `get_asset_balance`: the asset must be known (`check_asset_exists`), then `balanceOf`. Pending
outgoing amounts above the settled and pending incoming ones (a drain spent the inputs of a begun
operation) make rgb-lib panic: an `internal` error. -/
def assetBalance (w : Wallet) (assetId : String) (now : Option Nat := none) : Result Balance := do
  let _ ← w.asset? assetId
  let s := w.balanceSums assetId now
  if s.settled + s.pendingIncoming < s.pendingOutgoing then
    throw (.internal "pending outgoing cannot exceed available balance")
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

/-- The text of rgb-lib's panic on the fee of a transaction whose spent outputs `outs` BDK lacks
(`CalculateFeeError::MissingTxOut` unwrapped). -/
def missingTxOutPanic (outs : List Outpoint) : String :=
  let shown := outs.map fun o => s!"OutPoint \{ txid: {o.txid}, vout: {o.vout} }"
  s!"called `Result::unwrap()` on an `Err` value: MissingTxOut([{", ".intercalate shown}])"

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
fee is computed from the outputs it spends (a funding transaction without inputs pays none); a
transaction spending outputs BDK lacks makes rgb-lib panic (`calculate_fee(..).unwrap()`). -/
def listTransactions (w : Wallet) : Result (List Transaction) :=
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
  (w.canonicalTxs.mergeSort fun a b => lexGe (key a) (key b)).mapM fun (tx, h) => do
    let sent := (tx.inputs.filterMap fun i => (w.indexedTxout? i.prevout).map (·.2.2)).map
      (·.value.toNat)
    let received := (tx.outputs.filter (w.ownerOf ·.script |>.isSome)).map (·.value.toNat)
    let missing := (tx.inputs.map (·.prevout)).filter fun o => (w.bdk.txout? o).isNone
    let some fee := w.bdk.fee? tx | throw (.internal (missingTxOutPanic missing))
    return { transactionType := kind tx.txid, txid := tx.txid, received := received.sum
             sent := sent.sum, fee, confirmationTime := h.map fun b => ⟨b.height, b.time⟩ }

/-- `psbt_signature_count`: the ECDSA and taproot script-path signatures of every input, refused
past the `u16` bound. -/
def psbtSignatureCount (p : Psbt) : Result Nat :=
  let n := (p.inputs.map fun i => i.partialSigs.length + i.tapScriptSigs.length).sum
  if n > Bound.u16 then .error .tooManySignaturesInPsbt else .ok n

/-- `inspect_psbt` (a parsed PSBT, or the text of its parse error): every input must carry the
output it spends, in input order; outputs with their address (none for `OP_RETURN`), script and
amount; whether the wallet owns each; the totals, each summed in order (past `u64::MAX` rgb-lib's
`expect` panics: an `internal` error), the fee, the signature count and the virtual size of the
unsigned transaction, which has no witness. -/
def inspectPsbt (w : Wallet) (psbt : Except String Psbt) : Result PsbtInspection := do
  let p ← readPsbt psbt
  let overflow : Error := .internal "should never overflow"
  let mut inputs : List PsbtInputInfo := []
  let mut totalIn := 0
  for (pin, i) in p.inputs.zip p.tx.inputs do
    let some u := pin.witnessUtxo | throw (.psbtInspection "cannot inspect non-segwit PSBT")
    totalIn := totalIn + u.value.toNat
    if totalIn > Bound.u64 then throw overflow
    inputs := inputs ++ [⟨i.prevout, u.value.toNat, w.isMine u.script⟩]
  let mut totalOut := 0
  for o in p.tx.outputs do
    totalOut := totalOut + o.value.toNat
    if totalOut > Bound.u64 then throw overflow
  let outputs := p.tx.outputs.map fun o =>
    { address := if o.script.isOpReturn then none else o.script.address? w.data.bitcoinNetwork
      scriptPubkeyHex := o.script.hex, amountSat := o.value.toNat
      isOpReturn := o.script.isOpReturn, isMine := w.isMine o.script : PsbtOutputInfo }
  return { txid := p.tx.txid, inputs, outputs, totalInputSat := totalIn, totalOutputSat := totalOut
           feeSat := totalIn - totalOut, signatureCount := ← psbtSignatureCount p
           sizeVbytes := p.tx.baseLen }

/-- `get_transfer_data`'s kind: an incoming batch is an issuance when its colorings, at least
one, are all issues, else a receive by its recipient type; an outgoing one is named by the main
transition its operation recorded. -/
def kindOf (t : DbTransfer) (a : DbAssetTransfer) (b : DbBatchTransfer) (cs : List DbColoring) :
    TransferKind :=
  if b.incoming then
    if !cs.isEmpty && cs.all (·.type == .issue) then .issuance
    else match t.recipientType with
      | some (.blind _) => .receiveBlind
      | some (.witness _) => .receiveWitness
      | none => .issuance
  else match a.transitionType with
    | some .inflate => .inflation
    | some .burn => .burn
    | some .link => .link
    | some .mint => .mint
    | _ => .send

/-- Kind of a transfer as `list_transfers` shows it; `send` when its rows are missing. -/
def transferKind (w : Wallet) (t : DbTransfer) : TransferKind :=
  match w.db.assetTransfers.find? (·.idx == t.assetTransferIdx) with
  | none => .send
  | some a => match w.db.batch? a.batchTransferIdx with
    | none => .send
    | some b => kindOf t a b (w.db.coloringsOf a.idx)

/-- A transfer as `list_transfers` shows it (`get_transfer_data`, `to_transfer`): a consignment
and a PSBT only when their file is on disk. -/
def transferView (w : Wallet) (files : WalletFiles) (t : DbTransfer) (a : DbAssetTransfer)
    (b : DbBatchTransfer) : TransferView :=
  let cs := (w.db.coloringsOf a.idx).mergeSort (·.idx ≤ ·.idx)
  let kind := kindOf t a b cs
  let txoOf (c : DbColoring) := w.db.txoByIdx? c.txoIdx
  -- an inflation's issue colorings count as received
  let receiveUtxo := match t.recipientType with
    | some (.blind o) => some o
    | some (.witness v) =>
      let cands := (cs.filter fun c => c.type == .receive || c.type == .issue).filterMap txoOf
      ((cands.filter fun x => some x.outpoint.vout == v).mergeSort (·.idx ≤ ·.idx)).head?.map
        (·.outpoint)
    | none => none
  let changeUtxos := if kind.isIncoming then [] else
    (((cs.filter (·.type == .change)).filterMap txoOf).mergeSort (·.idx ≤ ·.idx)).eraseDups.map
      (·.outpoint)
  let consignmentPath := match kind with
    | .send | .burn | .link | .mint => do
      let txid ← b.txid
      let id ← a.assetId
      if (files.sentConsignmentAt? id txid).isSome then some (w.sendConsignmentPath id txid)
      else none
    | .inflation => none
    | .receiveBlind | .receiveWitness =>
      let p := w.receiveConsignmentPath t
      if w.receivedAt files p then some p else none
    -- an issuance writes its contract before its rows
    | .issuance => a.assetId.map w.issueConsignmentPath
  let psbtPath := if kind.isIncoming then none else
    b.txid.bind fun x => if w.psbtOnDisk x then some (w.unsignedPsbtPath x) else none
  let endpoints := (w.db.recipientProxiesOf t.idx).map fun e =>
    ({ endpoint := e.endpoint, used := e.used } : TransferTransportEndpoint)
  { idx := t.idx, batchTransferIdx := b.idx, createdAt := b.createdAt, updatedAt := b.updatedAt
    status := b.status, requestedAssignment := t.requestedAssignment
    assignments := (cs.filter (·.type != .input)).map (·.assignment), kind, txid := b.txid
    recipientId := t.recipientId, receiveUtxo, changeUtxos, expirationTimestamp := b.expiration
    receiveAmountPolicy := t.receiveAmountPolicy, transportEndpoints := endpoints
    senderTransportEndpoint := w.db.senderProxyOf? t.idx, invoiceString := t.invoiceString
    consignmentPath, psbtPath }

/-- Each transfer of a user-driven asset transfer the filter admits, with its asset transfer and
batch, by transfer index (`get_transfers_db_data`, `build_transfers`). -/
def transferRows (w : Wallet) (filter : AssetFilter) :
    List (DbTransfer × DbAssetTransfer × DbBatchTransfer) :=
  (w.db.transfers.mergeSort (·.idx ≤ ·.idx)).filterMap fun t => do
    let a ← w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)
    guard (a.userDriven && filter.admits a.assetId)
    let b ← w.db.batch? a.batchTransferIdx
    pure (t, a, b)

/-- `list_transfers`: a filter's asset must be known, then a scope's batch; an unknown TXID gives
no transfer. The consignment paths of receives come from the wallet's files in `world`. -/
def listTransfers (w : Wallet) (world : World) (filter : AssetFilter)
    (scope : TransferScope := .all) : Result (List TransferView) := do
  if let .id x := filter then
    let _ ← w.asset? x
  if let .batchTransfer i := scope then
    if (w.db.batch? i).isNone then throw (.batchTransferNotFound i)
  let files := world.filesOf w.walletDir
  return ((w.transferRows filter).filter fun (_, _, b) =>
    scope.admits b.idx (b.txid.map toString)).map fun (t, a, b) => w.transferView files t a b

/-- Status of every transfer of an asset, by batch index. -/
def transferStatuses (w : Wallet) (assetId : String) : List (Nat × TransferStatus × TransferKind) :=
  (w.db.transfers.filterMap fun t =>
    (w.db.assetTransfers.find? (·.idx == t.assetTransferIdx)).bind fun a =>
      if a.assetId == some assetId && a.userDriven then
        (w.db.batch? a.batchTransferIdx).map fun b => (b.idx, b.status, w.transferKind t)
      else none)

end Wallet

/-- A wallet step that talks to the proxies and the chain of the world. -/
abbrev Net := ExceptT Error (StateM World)

namespace Net

/-- A wallet result as a step. -/
def ofResult {α : Type} : Result α → Net α
  | .ok a => pure a
  | .error e => throw e

/-- The step's result, as a value. -/
def attempt {α : Type} (x : Net α) : Net (Result α) :=
  tryCatch (Except.ok <$> x) fun e => pure (.error e)

/-- Run a step on a world: its result and the world after it. -/
def exec {α : Type} (x : Net α) (world : World) : Result α × World :=
  Id.run (StateT.run (ExceptT.run x) world)

/-- The wallet's clock. -/
def now : Net Nat := do return (← get).now

/-- A step on the world's file system: what it writes stays when it fails. -/
def ofFs {α : Type} (x : Backup.FsM α) : Net α := do
  let world ← get
  let (r, fs) := x.exec world.fs
  set { world with fs := fs }
  Net.ofResult r

end Net

end Rgb.Lib
