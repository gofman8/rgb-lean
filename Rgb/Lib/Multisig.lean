import Rgb.Lib.Contracts
import Rgb.Lib.Operations

/-!
# rgb-lib multisig wallets

A multisig wallet (`MultisigWallet`, `wallet/multisig.rs`) is a wallet with the keys of a group
(`Lib.MultisigKeys`) that coordinates through a hub (`Lib.Hub`): its stash, database rows,
balances and listings are a wallet's, and the operations every wallet shares run with the hooks
of `Lib.HubClient`. Every cosigner runs its own wallet with the same keys and derives the same
scripts.

A cosigner initiates an operation with a dry-run `_begin` and posts it to the hub with its
unsigned PSBT (`*_init`); the cosigners answer with an ACK (the PSBT signed by their own
singlesig signer) or a NACK. The hub approves the operation when the ACKs reach the threshold and
discards it when they can no longer reach it. Each wallet processes the hub's operations one at a
time, in index order (`sync_with_hub`): an approved operation is executed (its signed PSBTs
combined, finalized with the wallet's descriptors, and ended as a singlesig `_end` ends it), a
discarded one skipped, and either is then marked processed on the hub. Issuances and receives
are approved when they are posted: the other wallets import the contract or the receive. A
watch-only user reads the hub and follows the cosigners' decisions but changes nothing.

Calls run in `WalletM`, on the wallet and the world: what a call does to the hub, the proxies, the
chain and the files stays when it fails afterwards, while the wallet keeps the changes of the
database transactions (`txn`) that committed.
-/

namespace Rgb.Lib

namespace Multisig

/-! ## Results -/

/-- Voting status of an operation, as the wallet reports it (`MultisigVotingStatus`). -/
structure MultisigVotingStatus where
  ackedBy : List String
  nackedBy : List String
  threshold : Nat
  /-- This cosigner's answer, if any. -/
  myResponse : Option Bool
  deriving DecidableEq, Repr, Inhabited

/-- Details of an RGB operation (`SendDetails`, `InflateDetails`, `BurnDetails`). -/
structure OperationDetails where
  /-- The fascia in the `hub_ops` cache. -/
  fasciaPath : String
  minConfirmations : Nat
  entropy : Nat
  /-- Sends only. -/
  isDonation : Bool := false
  /-- Burns only. -/
  burnReason : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- An operation as the wallet reports it (`Operation`). An operation that needs votes
is to review (pending, not answered yet), pending (answered), completed (approved and
executed) or discarded; issuances and receives are completed. -/
inductive Operation where
  | toReview (t : OperationType) (psbt : Psbt) (details : Option OperationDetails)
    (status : MultisigVotingStatus)
  | pending (t : OperationType) (details : Option OperationDetails) (status : MultisigVotingStatus)
  | completed (t : OperationType) (txid : String) (details : Option OperationDetails)
    (status : MultisigVotingStatus)
  | discarded (t : OperationType) (details : Option OperationDetails)
    (status : MultisigVotingStatus)
  | issuanceCompleted (assetId : String)
  | blindReceiveCompleted (details : ReceiveData)
  | witnessReceiveCompleted (details : ReceiveData)
  deriving DecidableEq, Repr, Inhabited

/-- An operation and who initiated it (`OperationInfo`). -/
structure OperationInfo where
  operationIdx : Nat
  initiatorXpub : String
  operation : Operation
  deriving DecidableEq, Repr, Inhabited

/-- An answer to an operation (`RespondToOperation`): an ACK with the signed PSBT (parsed, or the
text of its parse error), or a NACK. -/
inductive RespondToOperation where
  | ack (psbt : Except String Psbt)
  | nack

/-- What an `_init` returns (`InitOperationResult`): the unsigned PSBT and the operation index. -/
structure InitOperationResult where
  psbt : Psbt
  operationIdx : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Calls -/

/-- A multisig wallet call: the wallet and the world. -/
abbrev WalletM := ExceptT Error (StateM (Wallet × World))

/-- The wallet. -/
def wallet : WalletM Wallet := return (← get).1

/-- A result as a call. -/
def ofResult {α : Type} (r : Result α) : WalletM α :=
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- A step on the world; the wallet stays. -/
def net {α : Type} (x : Net α) : WalletM α := do
  let (w, world) ← get
  let (r, world) := x.exec world
  set (w, world)
  ofResult r

/-- A database transaction: the wallet's changes are kept when the body succeeds, the world's in
any case. -/
def txn {α : Type} (body : Wallet → Net (Wallet × α)) : WalletM α := do
  let (w, world) ← get
  let (r, world) := (body w).exec world
  match r with
  | .ok (w', a) => set (w', world); return a
  | .error e => set (w, world); throw e

/-- `check_online`. -/
def checkOnline (o : Online) : WalletM Unit := do ofResult ((← wallet).checkOnline o)

/-- `check_is_cosigner`: a watch-only user fails with `multisigUserNotCosigner`. -/
def checkIsCosigner : WalletM Unit := do
  if !(← wallet).isCosigner then throw .multisigUserNotCosigner

/-- `multisigUnexpectedData`: hub data the wallet cannot use. -/
def unexpected (d : String) : Error := .multisigUnexpectedData d

/-! ### Going online and addresses -/

/-- `%HH` escapes decoded, one character per byte. -/
def percentDecode : List Char → List Char
  | '%' :: a :: b :: rest =>
    match Hex.digitValue? a, Hex.digitValue? b with
    | some x, some y => Char.ofNat (16 * x + y) :: percentDecode rest
    | _, _ => '%' :: percentDecode (a :: b :: rest)
  | c :: rest => c :: percentDecode rest
  | [] => []

/-- Whether `go_online` takes a hub URL: `Url::parse` with an `http` or `https` scheme and a
host, approximated; IDNA and IPv4 numbers are not checked. -/
def validHubUrl (url : String) : Bool := Id.run do
  let cs := url.toList.filter fun c => c != '\t' && c != '\n' && c != '\r'
  let trim (l : List Char) : List Char := l.dropWhile (·.toNat ≤ 32)
  let cs := (trim (trim cs).reverse).reverse
  let scheme := cs.takeWhile (· != ':')
  let some first := scheme.head? | return false
  if !first.isAlpha || !scheme.all (fun c => c.isAlphanum || "+-.".contains c) then return false
  if !["http", "https"].contains (String.ofList scheme).toLower then return false
  let rest := ((cs.drop (scheme.length + 1)).dropWhile fun c => c == '/' || c == '\\')
  let authority := rest.takeWhile fun c => !"/\\?#".contains c
  let hostPort := (authority.reverse.takeWhile (· != '@')).reverse
  let (hostOk, afterHost) := match hostPort with
    | '[' :: r =>
      match Rgb.Invoice.Uri.readV6 r with
      | some (']' :: after) => (true, after)
      | _ => (false, [])
    | l =>
      let name := l.takeWhile (· != ':')
      let decoded := percentDecode name
      (!decoded.isEmpty && decoded.all fun c =>
          c.toNat > 32 && c.toNat != 127 && !"#%/:<>?@[\\]^|".contains c,
        l.drop name.length)
  match afterHost with
  | [] => return hostOk
  | ':' :: port =>
    return hostOk && port.all Char.isDigit &&
      port.foldl (fun n d => min 65536 (n * 10 + (d.toNat - 48))) 0 ≤ 65535
  | _ => return false

/-- `go_online`: the hub URL (`validHubUrl`), the hub client built, the hub's info as `user`
(the token) and its `major.minor` rgb-lib version (`multisigHubService`), then the shared
`go_online` with the online options, which runs no UTXO check for a multisig wallet; the wallet
keeps the hub and the role it gave. -/
def goOnline (url : String) (user : HubUser) (localVersion : String := "0.3")
    (skipConsistencyCheck : Bool := false) (indexer : IndexerConfig := defaultIndexer)
    (evmChains : List (Nat × Evm.EvmChain) := []) (proxyAuthKeys : List (String × String) := [])
    (vanillaSyncLookback : Nat := 20) (failedWitnessReceiveGraceSecs : Nat := 604800) :
    WalletM Online := do
  if !validHubUrl url then
    throw (.multisigHubService "URL must be valid and start with http:// or https://")
  if let some e := (← get).2.clientBuildError then throw (.restClientBuild e)
  let info ← net (hubAt url "info" user fun h u => (h.info u).map (·, h))
  if localVersion != info.rgbLibVersion then
    throw (.multisigHubService ("rgb-lib version mismatch: " ++
      s!"local version is {localVersion} but hub requires {info.rgbLibVersion}"))
  let (w, world) ← get
  let (w, o, r) := w.goOnline world skipConsistencyCheck evmChains proxyAuthKeys
    vanillaSyncLookback failedWitnessReceiveGraceSecs indexer
  set (w, world)
  ofResult r
  set ({ w with hub := some ⟨url, user, info.userRole⟩ }, world)
  return o

/-- `hub_info`: online (watch-only included), then the hub's info. -/
def hubInfo (o : Online) : WalletM HubInfo := do
  checkOnline o
  net ((← wallet).hubRead "info" fun h u => h.info u)

/-- `get_address`: online, cosigner, a vanilla address the hub hands out; a backup becomes
required. -/
def getAddress (o : Online) : WalletM String := do
  checkOnline o
  checkIsCosigner
  txn fun w => do
    let (s, w) ← w.hubNewAddress .internal
    return (w.updateBackupInfo (← Net.now), w.addressOf s)

/-- The hub's text for an operation a cosigner marked already. -/
def alreadyMarked : String :=
  "Cannot mark operation as processed: already marked this operation as processed"

/-- `mark_operation_as_processed`: a cosigner marks the operation on the hub, one it marked already
being fine (other instances of the wallet, restored backups); the backup info then takes the
operation as the wallet's sync point. -/
def markProcessed (w : Wallet) (idx : Nat) : Net Wallet := do
  if w.isCosigner then
    match ← Net.attempt (w.hubCall "markoperationprocessed" fun h u =>
        (h.markProcessed u idx).map ((), ·)) with
    | .ok () => pure ()
    | .error e => if e != .multisigCannotMarkOperationProcessed alreadyMarked then throw e
  let now ← Net.now
  let info := { w.db.backupInfo with lastOperationTimestamp := now
                                     lastProcessedOperationIdx := some idx }
  return { w with db := { w.db with backupInfo := info } }

/-- The last operation the wallet processed (`get_local_last_processed_operation_idx`). -/
def lastProcessed (w : Wallet) : Nat := w.db.backupInfo.lastProcessedOperationIdx.getD 0

/-! ### Issuance -/

/-- The bytes of the media files of a contract in the wallet's media directory, one per
attachment. -/
def contractMedia (w : Wallet) (world : World) (schema : AssetSchema) (g : Genesis) :
    List String :=
  (extractAttachments schema g).filterMap fun a =>
    match world.fs.get? (Backup.join w.mediaDir (Hex.ofBytes a.digest)) with
    | some (.file t) => some t
    | _ => none

/-- `upload_and_process_issuance` once the contract is issued and saved: the contract posted as
an issuance with its media (no seed), then the operation marked processed. The model saves the
asset before the post, which no other step reads. -/
def postIssuance (w : Wallet) (assetId : String) : Net Wallet := do
  let c ← Net.ofResult (w.contractConsignment assetId)
  let world ← get
  let media := match AssetSchema.ofSchemaId? c.schemaId with
    | some schema => contractMedia w world schema c.genesis
    | none => []
  let idx ← w.hubCall "postoperation" fun h u => h.postOperation u .issuance
    ((.consignment, .contract c) :: media.map ((.media, .media ·))) none
  markProcessed w idx

/-- An issuance: online, cosigner, the singlesig issuance (its checks, UTXOs and save), then
`postIssuance`, all in one database transaction. -/
def issue {α : Type} (o : Online) (run : Wallet → Net (Wallet × α)) (assetId : α → String) :
    WalletM α := do
  checkOnline o
  checkIsCosigner
  txn fun w => do
    let (w, a) ← run w
    return (← postIssuance w (assetId a), a)

/-- `issue_asset_nia`. -/
def issueAssetNia (o : Online) (ticker name : String) (precision : Nat) (amounts : List Nat) :
    WalletM AssetNIA :=
  issue o (fun w => do Net.ofResult (w.issueAssetNia (← Net.now) ticker name precision amounts))
    (·.assetId)

/-- `issue_asset_cfa`, the media file posted with the contract. -/
def issueAssetCfa (o : Online) (name : String) (details : Option String) (precision : Nat)
    (amounts : List Nat) (filePath : Option String := none) : WalletM AssetCFA :=
  issue o (fun w => do Net.ofFs (w.issueAssetCfa (← Net.now) name details precision amounts
    filePath)) (·.assetId)

/-- `issue_asset_uda`, the token's media and attachments posted with the contract. -/
def issueAssetUda (o : Online) (ticker name : String) (details : Option String)
    (precision : Nat) (mediaFilePath : Option String := none)
    (attachmentsFilePaths : List String := []) : WalletM AssetUDA :=
  issue o (fun w => do Net.ofFs (w.issueAssetUda (← Net.now) ticker name details precision
    mediaFilePath attachmentsFilePaths)) (·.assetId)

/-- `issue_asset_ifa`: no link right, linked from no contract. -/
def issueAssetIfa (o : Online) (ticker name : String) (precision : Nat)
    (amounts inflationAmounts : List Nat) (rejectListUrl : Option String := none) :
    WalletM AssetIFA :=
  issue o (fun w => do Net.ofResult (w.issueAssetIfa (← Net.now) ticker name precision amounts
    inflationAmounts rejectListUrl)) (·.assetId)

/-! ### Receives -/

/-- The hex seed of an operation key. -/
def seedHex (seed : String) : String := Hex.ofBytes (Bytes.ofString seed)

/-- `receive_impl` (`blind_receive`, `witness_receive`): online, cosigner, transport endpoints
(no out-of-band exchange), then in one database transaction the receive data created (one
transfer per invoice, no address reused), posted with its seed, stored, the backup info and the
operation marked processed. -/
def receive (o : Online) (witness : Bool) (assetId : Option String) (a : Assignment)
    (policy : ReceiveAmountPolicy) (expiration : Nat) (endpoints : List String)
    (minConfirmations : Nat := 1) (encryption : Option Encryption := none) :
    WalletM ReceiveData := do
  checkOnline o
  checkIsCosigner
  if endpoints.isEmpty then throw .unsupportedTransportType
  txn fun w => do
    let (w, d) ← w.createReceiveData witness assetId a expiration endpoints 1 (some o) none
      encryption policy
    let m : ReceiveMetadata :=
      { invoice := d.invoice, minConfirmations, expirationTimestamp := d.expiration
        secretSeal := d.blindSeal, seed := some (seedHex d.operationSecretKey)
        retentionDeadline := d.retentionDeadline, receiveAmountPolicy := policy }
    let t : OperationType := if witness then .witnessReceive else .blindReceive
    let idx ← w.hubCall "postoperation" fun h u =>
      h.postOperation u t [(.operationData, .receive m)] (some (seedHex d.operationSecretKey))
    let (w, bi) := w.storeReceiveTransfer d minConfirmations
    let w ← markProcessed (w.updateBackupInfo (← Net.now)) idx
    return (w, ⟨d.invoice, d.recipientId, d.expiration, bi, d.recipientPubkey, d.address⟩)

/-- `blind_receive`. -/
def blindReceive (o : Online) (assetId : Option String) (a : Assignment)
    (policy : ReceiveAmountPolicy) (expiration : Nat) (endpoints : List String)
    (minConfirmations : Nat := 1) (encryption : Option Encryption := none) : WalletM ReceiveData :=
  receive o false assetId a policy expiration endpoints minConfirmations encryption

/-- `witness_receive`. -/
def witnessReceive (o : Online) (assetId : Option String) (a : Assignment)
    (policy : ReceiveAmountPolicy) (expiration : Nat) (endpoints : List String)
    (minConfirmations : Nat := 1) (encryption : Option Encryption := none) : WalletM ReceiveData :=
  receive o true assetId a policy expiration endpoints minConfirmations encryption

/-! ### Initiating operations -/

/-- `post_operation`: an RGB operation's fascia and data (the operation its begin prepared), then
always the PSBT; a send carries its operation seed. -/
def postOperation (w : Wallet) (t : OperationType) (p : Psbt) (op : Option PendingOp) :
    Net InitOperationResult := do
  let seed := if t.requiresSeed then op.bind (·.operationSecretKey) else none
  let files : List (FileType × FileContent) := match op with
    | some op => [(.fascia, .fascia (op.fascia.getD default)), (.operationData, .batchTransfer op)]
    | none => []
  let idx ← w.hubCall "postoperation" fun h u =>
    h.postOperation u t (files ++ [(.operationPsbt, .psbt p)]) seed
  return ⟨p, idx⟩

/-- An `_init`: online, cosigner, then in one database transaction the dry-run begin (the
addresses it takes from the hub stay taken) and the post. -/
def init (o : Online) (t : OperationType)
    (begin_ : Wallet → Net (Wallet × Psbt × Option PendingOp)) : WalletM InitOperationResult := do
  checkOnline o
  checkIsCosigner
  txn fun w => do
    let (w, p, op) ← begin_ w
    return (w, ← postOperation w t p op)

/-- `create_utxos_init`. -/
def createUtxosInit (o : Online) (upTo : Bool) (num : Option Nat := none)
    (size : Option Nat := none) (feeRate : Nat := 1) (skipSync : Bool := false) :
    WalletM InitOperationResult :=
  init o .createUtxos fun w => do
    let (w, p) ← w.createUtxosBeginImpl upTo num size feeRate (dryRun := true) skipSync
    return (w, p, none)

/-- `send_btc_init`. -/
def sendBtcInit (o : Online) (address : String) (amount : Nat) (feeRate : Nat := 1)
    (skipSync : Bool := false) : WalletM InitOperationResult :=
  init o .sendBtc fun w => do
    let (w, tx) ← Net.ofResult (w.sendBtcBeginImpl (← get) address amount feeRate true skipSync)
    return (w, w.psbtOf tx, none)

/-- `send_init`: the sender endpoint is required. -/
def sendInit (o : Online) (recipientMap : List (String × List Recipient)) (donation : Bool)
    (feeRate minConfirmations expiration : Nat) (senderEndpoint : String) :
    WalletM InitOperationResult :=
  init o .sendRgb fun w => do
    let (w, op) ← w.sendBeginImpl recipientMap donation feeRate minConfirmations expiration
      (some senderEndpoint) (dryRun := true)
    return (w, w.psbtOf op.tx, some op)

/-- `inflate_init`. -/
def inflateInit (o : Online) (assetId : String) (amounts : List Nat) (feeRate : Nat := 1)
    (minConfirmations : Nat := 1) : WalletM InitOperationResult :=
  init o .inflation fun w => do
    let (w, op) ← w.inflateBeginImpl assetId amounts feeRate minConfirmations true
    return (w, w.psbtOf op.tx, some op)

/-- `burn_init`. -/
def burnInit (o : Online) (assetId : String) (amount : Nat) (reason : Option String := none)
    (feeRate : Nat := 1) (minConfirmations : Nat := 1) : WalletM InitOperationResult :=
  init o .burn fun w => do
    let (w, op) ← w.burnBeginImpl assetId amount reason feeRate minConfirmations true
    return (w, w.psbtOf op.tx, some op)

/-! ### Processing operations -/

/-- The path of a hub file in the wallet's `hub_ops` cache. -/
def hubOpsPath (w : Wallet) (id : String) : String :=
  Backup.join (Backup.join w.walletDir hubOpsDir) id

/-- Cache files in `hub_ops`, downloading those missing (`get_or_download_files`). -/
def cacheFiles (w : Wallet) (files : List FileMetadata) : Net Unit :=
  modify fun world =>
    let f := world.filesOf w.walletDir
    world.setFiles w.walletDir { f with hubOps := (f.hubOps ++ files.map (·.fileId)).eraseDups }

/-- Empty the `hub_ops` cache. -/
def clearHubOps (w : Wallet) : Net Unit :=
  modify fun world => world.setFiles w.walletDir { world.filesOf w.walletDir with hubOps := [] }

/-- The first file of a type. -/
def findFile (files : List FileMetadata) (t : FileType) : Option FileMetadata :=
  files.find? (·.fileType == t)

/-- Operation data of a send, inflation or burn (`InfoBatchTransfer::extract_from_files`). -/
def batchData (files : List FileMetadata) : Result PendingOp :=
  match findFile files .operationData with
  | none => .error (unexpected "operation data not found")
  | some f =>
    match f.content with
    | .batchTransfer op => .ok op
    | _ => .error (unexpected "invalid operation data")

/-- Details of an operation (`extract_details`), read before anything else. -/
def extractDetails (w : Wallet) (t : OperationType) (files : List FileMetadata) :
    Result (Option OperationDetails) := do
  let rgb (tt : TypeOfTransition) (what kind : String) (single : Bool) :
      Result (Option OperationDetails) := do
    let some fascia := findFile files .fascia | throw (unexpected "cannot find fascia")
    let op ← batchData files
    if !op.isOperation tt then throw (unexpected s!"operation data is not of {what}")
    let n := op.recipients.length
    if single && n != 1 then
      throw (unexpected s!"expected 1 transfer for {kind}, got {n} transfers")
    let burnReason := match op.main with
      | .burn _ (some r) => some (Hex.ofBytes r)
      | _ => none
    return some { fasciaPath := hubOpsPath w fascia.fileId, minConfirmations := op.minConfirmations
                  entropy := op.entropy.toNat, isDonation := t == .sendRgb && op.donation
                  burnReason := if t == .burn then burnReason else none }
  match t with
  | .sendRgb => rgb .transfer "a send" "send" false
  | .inflation => rgb .inflate "an inflation" "inflation" true
  | .burn => rgb .burn "a burn" "burn" true
  | _ => return none

/-- The operation's unsigned PSBT (`extract_psbt_string`). -/
def operationPsbt (files : List FileMetadata) : Result Psbt :=
  match findFile files .operationPsbt with
  | none => .error (unexpected "PSBT not found")
  | some f =>
    match f.content with
    | .psbt p => .ok p
    | _ => .error (unexpected "invalid PSBT")

/-- Combine the ACK PSBTs (`combine_psbts_from_files`), in file order; at least two. -/
def combinePsbts (files : List FileMetadata) : Result Psbt := do
  let step (acc : Option Psbt × Bool) (f : FileMetadata) : Result (Option Psbt × Bool) := do
    let .psbt p := f.content | throw (unexpected "invalid PSBT")
    match acc.1 with
    | none => return (some p, false)
    | some c =>
      match c.combine? p with
      | some c' => return (some c', true)
      | none => throw .cannotCombinePsbts
  match ← (files.filter (·.fileType == .responsePsbt)).foldlM step (none, false) with
  | (some c, true) => return c
  | _ => throw (unexpected "insufficient PSBTs supplied")

/-- `finalize_psbt_impl`: BDK's finalizer with the wallet's descriptors finalizes every input. -/
def finalizeCombined (w : Wallet) (p : Psbt) : Result Psbt := do
  let (p, ok) := w.finalizeInputs p
  if !ok then throw .cannotFinalizePsbt
  return p

/-- `build_voting_status`: the hub must give a threshold. -/
def votingStatus (op : OperationResponse) (my : Option Bool) : Result MultisigVotingStatus :=
  match op.threshold with
  | none => .error (unexpected "operation with status should have a threshold")
  | some t =>
    .ok { ackedBy := op.ackedBy, nackedBy := op.nackedBy, threshold := t, myResponse := my }

/-- `reconstruct_rgb_transfer_directory`: the operation's directory from its data and fascia. -/
def reconstruct (w : Wallet) (files : List FileMetadata) (txid : Txid) : Result Wallet := do
  let op ← batchData files
  let some f := findFile files .fascia | throw (unexpected "fascia not found")
  let .fascia fascia := f.content | throw (unexpected "invalid fascia")
  let op := { op with fascia := some fascia }
  return { w with pending := (w.pending.filter (·.txid != txid)) ++ [op] }

/-- `finalize_and_execute`: the `_end` of the operation with the finalized PSBT; a send, an
inflation or a burn that cannot end any more (`cannotEndTransfer`) was executed before. Gives the
txid. -/
def execute (w : Wallet) (t : OperationType) (p : Psbt) : Net (Wallet × String) := do
  let ended (r : Net (Wallet × OperationResult)) : Net (Wallet × String) := do
    match ← Net.attempt r with
    | .ok (w', res) => return (w', toString res.txid)
    | .error (.cannotEndTransfer txid) => return (w, txid)
    | .error e => throw e
  match t with
  | .createUtxos | .sendBtc =>
    let type : WalletTransactionType := if t == .createUtxos then .createUtxos else .sendBtc
    let (w, world, _) ← Net.ofResult (w.vanillaEndImpl (← get) p type)
    set world
    return (w, toString p.txid)
  | .sendRgb => ended (w.sendEndStep p)
  | .inflation => ended (w.operationEndStep p .inflate)
  | .burn => ended (w.operationEndStep p .burn)
  | _ => throw (.internal "only operations with a PSBT are executed")

/-- `handle_operation`: the details first; a pending operation is to review (with its PSBT) or
pending; an approved one has its ACK PSBTs combined and finalized, its directory reconstructed,
and is executed and marked processed in one database transaction; a discarded one is marked. -/
def handleOperation (op : OperationResponse) (files : List FileMetadata) : WalletM Operation := do
  let details ← ofResult (extractDetails (← wallet) op.opType files)
  match op.status, op.myResponse with
  | .pending, none =>
    let p ← ofResult (operationPsbt files)
    return .toReview op.opType p details (← ofResult (votingStatus op none))
  | .pending, my => return .pending op.opType details (← ofResult (votingStatus op my))
  | .approved, _ =>
    let p ← ofResult (combinePsbts files)
    let p ← ofResult (finalizeCombined (← wallet) p)
    let txid ← txn fun w => do
      let w ← if op.opType.isRgb then Net.ofResult (reconstruct w files p.txid) else pure w
      let (w, txid) ← execute w op.opType p
      return (← markProcessed (w.updateBackupInfo (← Net.now)) op.idx, txid)
    return .completed op.opType txid details (← ofResult (votingStatus op op.myResponse))
  | .discarded, my =>
    txn fun w => do return (← markProcessed w op.idx, ())
    return .discarded op.opType details (← ofResult (votingStatus op my))

/-- `accept_issuance_consignment`: the posted contract (`internal` for one that does not load, as
`ValidContract::load_file` fails), its schema, the stash import, its media (as many as the
contract's attachments, each one's digest among theirs, saved to the media directory), then each
contract allocation's TXO, after a colored sync registering spent outputs for one not known (a
TXO still not known is `internal`, where rgb-lib panics), and the save (`finalizeIssuance`). -/
def acceptIssuance (w : Wallet) (files : List FileMetadata) : Net (Wallet × String) := do
  let some f := findFile files .consignment | throw (unexpected "issuance consignment not found")
  let .contract c := f.content | throw (.internal "invalid contract")
  let some schema := AssetSchema.ofSchemaId? c.schemaId
    | throw (.unknownRgbSchema (toString c.schemaId))
  let stock ← Net.ofResult ((w.stock.consumeGenesis c.genesis).mapError fun e =>
    .internal (reprStr e))
  let medias := files.filter (·.fileType == .media)
  let attachments := extractAttachments schema c.genesis
  if medias.length != attachments.length then
    throw (unexpected s!"expected {attachments.length} media files, got {medias.length}")
  let digests := attachments.map (Hex.ofBytes ·.digest)
  for m in medias do
    let bytes := match m.content with
      | .media b => b
      | other => reprStr other
    let d := ProxyCrypto.sha256Hex bytes
    if !digests.contains d then throw (unexpected "media digest mismatch")
    let path := Backup.join w.mediaDir d
    modify fun world =>
      if world.fs.exists_ path then world
      else { world with fs := world.fs.write path (.file bytes) }
  let now ← Net.now
  let data := w.assetDataOf schema c.genesis now
  let mut w := { w with stock }
  let mut allocs : List (DbTxo × Assignment) := []
  for (o, op, st) in stock.allocations c.contractId do
    if (w.db.txo? o).isNone then
      w ← Net.ofResult (w.syncWallet (← get) ⟨.colored, .fastSync⟩ true)
    let some t := w.db.txo? o | throw (.internal "should exist")
    allocs := allocs ++ [(t, Wallet.assignmentOf op st)]
  let (saved, _) ← Net.ofResult (w.finalizeIssuance now c.genesis allocs data)
  return (saved.updateBackupInfo now, toString c.contractId)

/-- `import_receive_data`: the receive metadata, its invoice read (`Invoice::new`) and its
endpoints (`convert_transport_endpoints`); a blind receive's seal, a witness receive's script (a
concealed seal paid is `internal`, where rgb-lib panics); the seed (hex); then the transfer stored
as the initiator stored it. -/
def importReceive (w : Wallet) (witness : Bool) (files : List FileMetadata) :
    Net (Wallet × ReceiveData) := do
  let some f := findFile files .operationData | throw (unexpected "receive data not found")
  let .receive m := f.content | throw (unexpected "invalid receive data")
  let inv ← Net.ofResult (Invoice.new walletCodec m.invoice)
  let d := inv.invoiceData
  let endpoints ← Net.ofResult (Wallet.proxyUrls d.transportEndpoints)
  let (blindSeal, recipientType, script) ← if !witness then do
      let some g := m.secretSeal | throw (unexpected "secret seal not found")
      pure (some g, RecipientTypeFull.blind (g.outpoint?.getD default), none)
    else
      match scriptOfRecipientId d.recipientId with
      | some s => pure (none, RecipientTypeFull.witness none, some s)
      | none => throw (.internal "witness receive invoice pays a concealed seal")
  let address := script.map w.addressOf
  let seed? := (m.seed.bind Hex.toBytes?).bind fun b => String.fromUTF8? (ByteArray.mk b.toArray)
  let some seed := seed? | throw (unexpected "invalid operation seed")
  let rd : ReceiveDataInternal :=
    { assetId := d.assetId, assignment := d.assignment, policy := m.receiveAmountPolicy
      invoice := m.invoice, recipientId := d.recipientId, endpoints, createdAt := ← Net.now
      expiration := m.expirationTimestamp, blindSeal, recipientType, script
      operationSecretKey := seed, recipientPubkey := d.publicKey.getD ""
      encryption := d.encryption, retentionDeadline := m.retentionDeadline, quota := 1
      invoiceDeadline := none, receiveDir := none, address, earlierToShare := [] }
  let (w, bi) := w.storeReceiveTransfer rd m.minConfirmations
  return (w, ⟨m.invoice, d.recipientId, m.expirationTimestamp, bi, rd.recipientPubkey, address⟩)

/-- Whether an operation is legacy (`is_legacy_operation`): a send or receive whose
operation data lacks its operation key. A missing data file is left to the handlers. -/
def isLegacy (op : OperationResponse) : Result Bool :=
  match op.opType.keyName?, findFile op.files .operationData with
  | some key, some f =>
    match f.content.hasKey? key with
    | some b => .ok !b
    | none => .error (unexpected "invalid operation data")
  | _, _ => .ok false

/-- `process_operation`: its files cached; a legacy operation stops here, never marked; an
issuance or a receive (approved when posted) is imported and marked in one database
transaction; the others are handled (`handleOperation`). -/
def processOperation (op : OperationResponse) : WalletM Operation := do
  net (cacheFiles (← wallet) op.files)
  if ← ofResult (isLegacy op) then throw (.multisigLegacyOperation op.idx)
  match op.opType with
  | .issuance =>
    if op.status != .approved then throw (unexpected "unexpected issuance status")
    let id ← txn fun w => do
      let (w, id) ← acceptIssuance w op.files
      return (← markProcessed w op.idx, id)
    return .issuanceCompleted id
  | .blindReceive | .witnessReceive =>
    if op.status != .approved then throw (unexpected "unexpected receive status")
    let witness := op.opType == .witnessReceive
    let d ← txn fun w => do
      let (w, d) ← importReceive w witness op.files
      return (← markProcessed w op.idx, d)
    return if witness then .witnessReceiveCompleted d else .blindReceiveCompleted d
  | _ => handleOperation op op.files

/-- A refresh of every waiting transfer as `sync_with_hub` runs it (`refresh_impl` without a
sync). -/
def refreshAll (w : Wallet) : Net Wallet := do
  let (w, _) ← w.refreshStep none [] true
  return w

/-- `sync_with_hub`: online; one database transaction with a colored and a vanilla full sync
(revealing the hub's indices) and two refreshes; then the next operation after the wallet's sync
point, if any, processed. An approved send, inflation, burn or receive is refreshed once more in
its own transaction, a send or a receive twice (the second refresh's error ignored); an approved
or discarded operation empties the `hub_ops` cache; a backup becomes required. -/
def syncWithHub (o : Online) : WalletM (Option OperationInfo) := do
  checkOnline o
  let next ← txn fun w => do
    let w ← Net.ofResult (w.syncWallet (← get) ⟨.colored, .fullSync⟩)
    let w ← Net.ofResult (w.syncWallet (← get) ⟨.vanilla w.vanillaSyncLookback, .fullSync⟩)
    let w ← refreshAll (← refreshAll w)
    return (w, lastProcessed w + 1)
  let some op ← net ((← wallet).hubRead "getoperationbyidx" fun h u => h.getOperation u next)
    | return none
  let operation ← processOperation op
  let refreshed : List OperationType :=
    [.sendRgb, .inflation, .burn, .witnessReceive, .blindReceive]
  if op.status == .approved && refreshed.contains op.opType then
    txn fun w => do return (← refreshAll w, ())
    if !(op.opType == .inflation || op.opType == .burn) then
      try txn fun w => do return (← refreshAll w, ()) catch _ => pure ()
  if op.status == .approved || op.status == .discarded then net (clearHubOps (← wallet))
  txn fun w => do return (w.updateBackupInfo (← Net.now), ())
  return some ⟨op.idx, op.initiator, operation⟩

/-- `respond_to_operation`: online, cosigner; the operation must exist, be pending and have no
answer of the wallet's; an ACK's PSBT must parse, carry a signature (`psbt_signature_count`) and
be of the operation's PSBT, its transaction; then the answer, the operation as the hub then gives
it processed, and a backup required. -/
def respondToOperation (o : Online) (idx : Nat) (r : RespondToOperation) :
    WalletM OperationInfo := do
  checkOnline o
  checkIsCosigner
  let w ← wallet
  let some op ← net (w.hubRead "getoperationbyidx" fun h u => h.getOperation u idx)
    | throw (.multisigOperationNotFound idx)
  if op.status != .pending then throw (.multisigCannotRespondToOperation "not pending")
  if op.myResponse.isSome then throw (.multisigCannotRespondToOperation "already responded")
  let psbt ← match r with
    | .nack => pure none
    | .ack text =>
      let p ← ofResult (readPsbt text)
      if (← ofResult (Wallet.psbtSignatureCount p)) == 0 then
        throw (.invalidPsbt "PSBT has no signatures")
      let some f := findFile op.files .operationPsbt
        | throw (unexpected "operation should have a PSBT")
      net (cacheFiles w [f])
      let .psbt opPsbt := f.content | throw (unexpected "invalid PSBT")
      if opPsbt.txid != p.txid then throw (.invalidPsbt "PSBT unrelated to operation")
      pure (some p)
  let resp ← net (w.hubCall "respondtooperation" fun h u => h.respond u idx psbt.isSome psbt)
  let operation ← processOperation resp
  txn fun w => do return (w.updateBackupInfo (← Net.now), ())
  return ⟨resp.idx, resp.initiator, operation⟩

/-! ### The shared calls -/

/-- `refresh`. -/
def refresh (o : Online) (assetId : Option String := none) (filter : List RefreshFilter := [])
    (skipSync : Bool := false) : WalletM (List (Nat × RefreshedTransfer)) := do
  let (w, world) ← get
  let (w, world, out) ← ofResult (w.refresh world o assetId filter skipSync)
  set (w, world)
  return out

/-- `fail_transfers`: online, cosigner, then the shared `fail_transfers`. -/
def failTransfers (o : Online) (batchIdx : Option Nat := none) (noAssetOnly : Bool := false)
    (skipSync : Bool := false) : WalletM Bool := do
  checkOnline o
  checkIsCosigner
  let (w, world) ← get
  let (w, world, r) := w.failTransfers world o batchIdx noAssetOnly skipSync
  set (w, world)
  ofResult r

/-- `delete_transfers`. -/
def deleteTransfers (batchIdx : Option Nat := none) (noAssetOnly : Bool := false) :
    WalletM Bool := do
  let (w, world) ← get
  let (w, changed) ← ofResult (w.deleteTransfers world.now batchIdx noAssetOnly)
  set (w, world)
  return changed

/-- `sync`: the shared sync, which does not ask the hub. -/
def sync (o : Online) (opts : SyncOptions := ⟨.colored, .fullSync⟩) : WalletM Unit := do
  let (w, world) ← get
  set (← ofResult (w.sync world o opts), world)

/-- `get_btc_balance`: the colored, then the vanilla keychain synced (`sync_wallet`) unless
skipped. -/
def getBtcBalance (o : Option Online) (skipSync : Bool := false) : WalletM BtcBalance := do
  let (w, world) ← get
  let (w, b) ← ofResult (w.getBtcBalance world o skipSync)
  set (w, world)
  return b

/-- `list_unspents`. -/
def listUnspents (o : Option Online) (settledOnly : Bool := false) (skipSync : Bool := false) :
    WalletM (List Unspent) := do
  let (w, world) ← get
  let (w, l) ← ofResult (w.listUnspentsWithSync world o settledOnly skipSync)
  set (w, world)
  return l

/-! ## A group of wallets -/

/-- Wallets of one group, each with its own data directory, in a world with their hub. -/
structure Group where
  world : World
  parties : List Wallet
  deriving Inhabited

/-- Wallet `i`. -/
def Group.party (g : Group) (i : Nat) : Wallet := g.parties[i]?.getD default

/-- Run a call as wallet `i` with its session's handle; the clock moves on by a second. -/
def Group.call {α : Type} (g : Group) (i : Nat) (f : Online → WalletM α) : Group × Result α :=
  let w := g.party i
  let (r, (w', world)) := Id.run ((f ⟨w.onlineId.getD 0⟩).run.run (w, g.world))
  ({ world := world.setTime (world.now + 1), parties := g.parties.set i w' }, r)

end Multisig

end Rgb.Lib
