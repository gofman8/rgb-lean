import Rgb.Lib.MultisigKeys

/-!
# The multisig hub

The server the cosigners of a multisig group coordinate through (`api/multisig_hub.rs` as the
rgb-lib client calls it): operations with their files, the cosigners' answers and the decisions
on transfers, and the address indices it hands out. The hub server is not part of rgb-lib, so
its rules are UNCERTAIN from rgb-lib's side: the model takes them from the rgb-multisig-hub
server source, and the rgb-lib tests agree with them. Each hub rule says so.
-/

namespace Rgb.Lib

namespace Multisig

/-! ## Operations and files -/

/-- Operation types (`OperationType`, wire values 1..8). -/
inductive OperationType where
  | createUtxos
  | issuance
  | sendRgb
  | sendBtc
  | inflation
  | blindReceive
  | witnessReceive
  | burn
  deriving DecidableEq, Repr, Inhabited

namespace OperationType

/-- Wire value. -/
def code : OperationType → Nat
  | createUtxos => 1 | issuance => 2 | sendRgb => 3 | sendBtc => 4 | inflation => 5
  | blindReceive => 6 | witnessReceive => 7 | burn => 8

/-- Issuances and receives are approved when posted; the other types need votes. -/
def autoApproved : OperationType → Bool
  | issuance | blindReceive | witnessReceive => true
  | _ => false

/-- Types posted with the operation seed (`OPERATION_TYPES_REQUIRING_SEED`). -/
def requiresSeed : OperationType → Bool
  | sendRgb | blindReceive | witnessReceive => true
  | _ => false

/-- RGB operations, whose data and fascia travel with them. -/
def isRgb : OperationType → Bool
  | sendRgb | inflation | burn => true
  | _ => false

/-- Hub rule: bitcoin-only operations need the vanilla threshold, RGB ones the colored
threshold; auto-approved ones have none. -/
def threshold? (t : OperationType) (colored vanilla : Nat) : Option Nat :=
  match t with
  | createUtxos | sendBtc => some vanilla
  | sendRgb | inflation | burn => some colored
  | issuance | blindReceive | witnessReceive => none

/-- Field of the operation data holding the operation key (`operation_key_name`). -/
def keyName? : OperationType → Option String
  | sendRgb => some "operation_secret_key"
  | blindReceive | witnessReceive => some "seed"
  | _ => none

end OperationType

/-- Hub status of an operation (`OperationStatus`). -/
inductive OperationStatus where
  | pending
  | approved
  | discarded
  deriving DecidableEq, Repr, Inhabited

/-- Kinds of operation files (`FileType`). -/
inductive FileType where
  | consignment
  | media
  | operationData
  | operationPsbt
  | responsePsbt
  | fascia
  deriving DecidableEq, Repr, Inhabited

/-- Multipart field a file is posted in (`FileType::field_name`). -/
def FileType.fieldName : FileType → String
  | .operationPsbt | .responsePsbt => "file_psbt"
  | .consignment => "file_consignment"
  | .media => "file_media"
  | .operationData => "file_operation_data"
  | .fascia => "file_fascia"

/-- A PSBT (symbolic): the txid of its unsigned transaction and the keys that signed. -/
structure Psbt where
  txid : String
  signers : List String := []
  deriving DecidableEq, Repr, Inhabited

namespace Psbt

/-- PSBT text: `psbt:<txid>`, then `:<key>` per signature. -/
def render (p : Psbt) : String := ":".intercalate ("psbt" :: p.txid :: p.signers)

/-- Parse PSBT text (`Psbt::from_str`). The model's texts hold `:`, which base64 lacks: any
other text is refused as text that is not base64 (`psbtParseError`). -/
def parse? (s : String) : Option Psbt :=
  match s.splitOn ":" with
  | "psbt" :: txid :: signers => if txid.isEmpty then none else some { txid, signers }
  | _ => none

/-- Add the signature of a key. -/
def sign (p : Psbt) (key : String) : Psbt := { p with signers := p.signers ++ [key] }

/-- `Psbt::combine`: PSBTs of one transaction, with their signatures merged. -/
def combine? (a b : Psbt) : Option Psbt :=
  if a.txid == b.txid then some { a with signers := (a.signers ++ b.signers).eraseDups } else none

end Psbt

/-- Operation data of a send, inflation or burn (`InfoBatchTransfer`): what the checks
read. -/
structure BatchTransferData where
  /-- Main transition of each asset transfer. -/
  transitions : List TypeOfTransition
  minConfirmations : Nat := 1
  entropy : Nat := 0
  donation : Bool := false
  burnReason : Option String := none
  /-- Operation seed of a send; legacy operation data lacks it. -/
  operationSecretKey : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Every transfer has main transition `t`, and there is one (`is_operation`). -/
def BatchTransferData.isOperation (d : BatchTransferData) (t : TypeOfTransition) : Bool :=
  !d.transitions.isEmpty && d.transitions.all (· == t)

/-- Operation data of a receive (`ReceiveMetadata`); its recipient id and key are the invoice's. -/
structure ReceiveMetadata where
  invoice : String
  minConfirmations : Nat := 1
  expirationTimestamp : Nat
  /-- The blinded UTXO of a blind receive. -/
  secretSeal : Option String := none
  /-- Operation seed (hex); legacy operation data lacks it. -/
  seed : Option String
  receiveAmountPolicy : ReceiveAmountPolicy := .whatever
  deriving DecidableEq, Repr, Inhabited

/-- Content of a hub file (symbolic). -/
inductive FileContent where
  | psbt (p : Psbt)
  | batchTransfer (d : BatchTransferData)
  | receive (m : ReceiveMetadata)
  | fascia (txid : String)
  /-- An issued contract with the digests of its attachments. -/
  | contract (assetId : String) (attachments : List String)
  | media (digest : String)
  /-- Bytes that are none of the above. -/
  | invalid
  deriving DecidableEq, Repr, Inhabited

/-- File id: hex SHA-256 of the content (a symbolic digest here). -/
def FileContent.fileId (c : FileContent) : String := (Digest.of "sha256" [reprStr c]).short

/-- Whether JSON operation data holds the key, not null; `none` for data that is not
JSON. -/
def FileContent.hasKey? (c : FileContent) (key : String) : Option Bool :=
  match c with
  | .batchTransfer d => some (key == "operation_secret_key" && d.operationSecretKey.isSome)
  | .receive m => some (key == "seed" && m.seed.isSome)
  | _ => none

/-- A file of an operation as the hub lists it (`FileMetadata`), with its content. -/
structure FileMetadata where
  fileId : String
  fileType : FileType
  postedBy : String
  content : FileContent
  deriving DecidableEq, Repr, Inhabited

/-- A file of posted content. -/
def FileMetadata.ofContent (t : FileType) (postedBy : String) (c : FileContent) : FileMetadata :=
  { fileId := c.fileId, fileType := t, postedBy, content := c }

/-! ## The hub -/

/-- Role of a hub user (`UserRole`). -/
inductive UserRole where
  | cosigner
  | watchOnly
  deriving DecidableEq, Repr, Inhabited

/-- Who calls the hub, as the token says: a cosigner by its colored account xpub, or a
watch-only user. -/
inductive HubUser where
  | cosigner (xpub : String)
  | watchOnly
  deriving DecidableEq, Repr, Inhabited

/-- Error body of a failed hub call (`APIErrorBody`): the message and the error name. -/
structure HubError where
  error : String
  name : String
  deriving DecidableEq, Repr, Inhabited

namespace HubError

/-- `CannotPostNewOperation`. -/
def cannotPost (d : String) : HubError :=
  ⟨s!"Cannot post new operation: {d}", "CannotPostNewOperation"⟩
/-- `CannotRespondToOperation`. -/
def cannotRespond (d : String) : HubError :=
  ⟨s!"Cannot respond to operation: {d}", "CannotRespondToOperation"⟩
/-- `CannotMarkOperationProcessed`. -/
def cannotMark (d : String) : HubError :=
  ⟨s!"Cannot mark operation as processed: {d}", "CannotMarkOperationProcessed"⟩
/-- `OperationNotFound`. -/
def operationNotFound : HubError := ⟨"Operation not found", "OperationNotFound"⟩
/-- `TransferStatusMismatch`. -/
def transferStatusMismatch : HubError :=
  ⟨"Transfer status already set to a different value", "TransferStatusMismatch"⟩
/-- `InvalidCount`. -/
def invalidCount : HubError := ⟨"Invalid count: must be greater than 0", "InvalidCount"⟩
/-- `InvalidRequest`. -/
def invalidRequest (d : String) : HubError := ⟨s!"Invalid request: {d}", "InvalidRequest"⟩
/-- A watch-only user on a cosigner route (the authentication layer). -/
def forbiddenRoute : HubError := ⟨"You don't have access to this resource", "Forbidden"⟩
/-- A watch-only user setting a transfer status. -/
def forbidden : HubError := ⟨"Forbidden", "Forbidden"⟩
/-- A token the hub does not accept. -/
def unauthorized : HubError := ⟨"Missing or invalid credentials", "Unauthorized"⟩

/-- The rgb-lib error of a hub error (`map_hub_error`). -/
def toError (e : HubError) : Error :=
  match e.name with
  | "CannotPostNewOperation" => .multisigOperationInProgress
  | "CannotRespondToOperation" => .multisigCannotRespondToOperation e.error
  | "CannotMarkOperationProcessed" => .multisigCannotMarkOperationProcessed e.error
  | "TransferStatusMismatch" => .multisigTransferStatusMismatch
  | _ => .multisigHubService e.error

end HubError

/-- A cosigner's record of one operation on the hub (`cosigner_op_status`). -/
structure Vote where
  ack : Option Bool := none
  /-- The signed PSBT of an ACK. -/
  psbt : Option FileMetadata := none
  processed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An operation the hub stores. -/
structure HubOperation where
  idx : Nat
  initiator : String
  opType : OperationType
  status : OperationStatus
  /-- Files posted with the operation and with the ACKs (`op_file`). -/
  files : List FileMetadata
  /-- Record of every cosigner, in configuration order. -/
  votes : List (String × Vote)
  deriving DecidableEq, Repr, Inhabited

/-- A transfer decision registered on the hub (`TransferStatusInfo`). -/
structure TransferStatusInfo where
  cosignerXpub : String
  accepted : Bool
  registeredAt : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An operation as the hub returns it to a user (`OperationResponse`). -/
structure OperationResponse where
  idx : Nat
  initiator : String
  opType : OperationType
  status : OperationStatus
  /-- Cosigners that ACKed and NACKed, sorted. -/
  ackedBy : List String
  nackedBy : List String
  threshold : Option Nat
  /-- The calling cosigner's answer; `none` for a watch-only user. -/
  myResponse : Option Bool
  processed : Bool
  files : List FileMetadata
  deriving DecidableEq, Repr, Inhabited

/-- What the hub tells about itself (`InfoResponse`, `HubInfo`). -/
structure HubInfo where
  minRgbLibVersion : String := "0.3"
  maxRgbLibVersion : String := "0.3"
  rgbLibVersion : String
  lastOperationIdx : Option Nat
  userRole : UserRole
  deriving DecidableEq, Repr, Inhabited

/-- The hub server's state. -/
structure Hub where
  /-- Colored account xpubs of the cosigners: the hub knows cosigners by them. -/
  cosigners : List String
  thresholdColored : Nat
  thresholdVanilla : Nat
  /-- `major.minor` rgb-lib version every cosigner must run. -/
  rgbLibVersion : String := "0.3"
  /-- Operations in index order; indices start at 1. -/
  operations : List HubOperation := []
  /-- Next free address index of the vanilla (internal) and the colored (external)
  keychain. -/
  nextInternal : Nat := 0
  nextExternal : Nat := 0
  /-- First decision registered per batch transfer index. -/
  transferStatus : List (Nat × TransferStatusInfo) := []
  deriving DecidableEq, Repr, Inhabited

namespace Hub

/-- The hub of a group: the cosigners' colored account xpubs and the thresholds. -/
def ofKeys (k : MultisigKeys) : Hub :=
  { cosigners := k.cosigners.map (·.accountXpubColored), thresholdColored := k.thresholdColored
    thresholdVanilla := k.thresholdVanilla }

/-- Hub rule: a cosigner's token must name a configured cosigner (`Unauthorized`); a
watch-only user is refused on cosigner routes (`Forbidden`). Returns the cosigner. -/
def auth (h : Hub) (u : HubUser) (cosignerRoute : Bool) : Except HubError (Option String) :=
  match u with
  | .cosigner x => if h.cosigners.contains x then .ok (some x) else .error .unauthorized
  | .watchOnly => if cosignerRoute then .error .forbiddenRoute else .ok none

/-- Operation `idx`. -/
def operation? (h : Hub) (idx : Nat) : Option HubOperation :=
  if idx == 0 then none else h.operations[idx - 1]?

/-- Replace an operation. -/
def setOperation (h : Hub) (op : HubOperation) : Hub :=
  { h with operations := h.operations.set (op.idx - 1) op }

/-- Index of the last operation, if any. -/
def lastOperationIdx (h : Hub) : Option Nat :=
  if h.operations.isEmpty then none else some h.operations.length

/-- Threshold of an operation type. -/
def threshold? (h : Hub) (t : OperationType) : Option Nat :=
  t.threshold? h.thresholdColored h.thresholdVanilla

/-- A cosigner's record of an operation. -/
def vote (op : HubOperation) (x : String) : Vote := (op.votes.lookup x).getD {}

/-- Last operation a cosigner marked processed; 0 when none. -/
def lastProcessed (h : Hub) (x : String) : Nat :=
  h.operations.foldl (fun acc op => if (vote op x).processed then max acc op.idx else acc) 0

/-- Hub rule: an operation as a user sees it. The files are the operation's own, ACK
PSBTs included and listed as posted by the initiator, then the ACK PSBTs of the other
cosigners once more. -/
def view (h : Hub) (op : HubOperation) (x : Option String) : OperationResponse :=
  let mine := x.map (vote op)
  let sorted (l : List String) := l.mergeSort fun a b => decide (a ≤ b)
  let byAck (b : Bool) := sorted (op.votes.filterMap fun (c, v) =>
    if v.ack == some b then some c else none)
  { idx := op.idx, initiator := op.initiator, opType := op.opType, status := op.status
    ackedBy := byAck true, nackedBy := byAck false, threshold := h.threshold? op.opType
    myResponse := mine.bind (·.ack), processed := mine.any (·.processed)
    files := op.files ++ op.votes.filterMap fun (c, v) =>
      if c == op.initiator then none else v.psbt }

/-- `GET /info`. -/
def info (h : Hub) (u : HubUser) : Except HubError HubInfo := do
  let x ← h.auth u false
  return { rgbLibVersion := h.rgbLibVersion, lastOperationIdx := h.lastOperationIdx
           userRole := if x.isSome then .cosigner else .watchOnly }

/-- `POST /getoperationbyidx`: the operation, or `none`. -/
def getOperation (h : Hub) (u : HubUser) (idx : Nat) :
    Except HubError (Option OperationResponse) := do
  let x ← h.auth u false
  return (h.operation? idx).map (h.view · x)

/-- `POST /postoperation` (hub rules): one pending operation at a time, and the poster has
processed every operation; the initiator does not count as an ACK. The seed rule is
the one the rgb-lib client states. -/
def postOperation (h : Hub) (u : HubUser) (t : OperationType)
    (files : List (FileType × FileContent)) (seed : Option String) :
    Except HubError (Nat × Hub) := do
  let some x ← h.auth u true | throw .forbiddenRoute
  if h.operations.any (·.status == .pending) then
    throw (.cannotPost "another operation is still pending")
  if h.operations.any fun op => !(vote op x).processed then
    throw (.cannotPost "initiator has unprocessed operations")
  if seed.isSome && !t.requiresSeed then throw (.invalidRequest "unexpected field 'seed'")
  if seed.isNone && t.requiresSeed then throw (.invalidRequest "missing field 'seed'")
  if files.isEmpty then throw (.invalidRequest "no files nor PSBT provided")
  let idx := h.operations.length + 1
  let op : HubOperation :=
    { idx, initiator := x, opType := t, status := if t.autoApproved then .approved else .pending
      files := files.map fun (ft, c) => .ofContent ft x c
      votes := h.cosigners.map fun c => (c, {}) }
  return (idx, { h with operations := h.operations ++ [op] })

/-- `POST /respondtooperation` (hub rules): a cosigner answers once, and only the next
operation it has to process. Approved when the ACKs reach the threshold, discarded when
the NACKs exceed the count minus the threshold (the ACKs can no longer reach it). -/
def respond (h : Hub) (u : HubUser) (idx : Nat) (ack : Bool) (psbt : Option Psbt) :
    Except HubError (OperationResponse × Hub) := do
  let some x ← h.auth u true | throw .forbiddenRoute
  if ack && psbt.isNone then throw (.invalidRequest "ACK requires PSBT file")
  let some op := h.operation? idx | throw .operationNotFound
  if op.status != .pending then throw (.cannotRespond "operation is not pending")
  if (vote op x).ack.isSome then throw (.cannotRespond "already responded to this operation")
  if idx != h.lastProcessed x + 1 then
    throw (.cannotRespond "operation is not the next one to be processed")
  let file := psbt.map fun p => FileMetadata.ofContent .responsePsbt x (.psbt p)
  let votes := op.votes.map fun (c, v) =>
    if c == x then (c, { v with ack := some ack, psbt := file }) else (c, v)
  let acks := (votes.filter (·.2.ack == some true)).length
  let nacks := (votes.filter (·.2.ack == some false)).length
  let t := (h.threshold? op.opType).getD 0
  let status : OperationStatus :=
    if acks ≥ t then .approved else if nacks > h.cosigners.length - t then .discarded else .pending
  let listed := (file.map fun f => { f with postedBy := op.initiator }).toList
  let op := { op with votes, status, files := op.files ++ listed }
  let h := h.setOperation op
  return (h.view op (some x), h)

/-- `POST /markoperationprocessed` (hub rules): not a pending operation, and once. -/
def markProcessed (h : Hub) (u : HubUser) (idx : Nat) : Except HubError Hub := do
  let some x ← h.auth u true | throw .forbiddenRoute
  let some op := h.operation? idx | throw .operationNotFound
  if op.status == .pending then
    throw (.cannotMark "a pending operation cannot be marked as processed")
  let some v := op.votes.lookup x | throw .operationNotFound
  if v.processed then throw (.cannotMark "already marked this operation as processed")
  return h.setOperation { op with votes := op.votes.map fun (c, w) =>
    if c == x then (c, { w with processed := true }) else (c, w) }

/-- `POST /bumpaddressindices` (hub rules): reserve `count` indices of a keychain
(vanilla: internal) and return the first. -/
def bumpAddressIndices (h : Hub) (u : HubUser) (count : Nat) (internal : Bool) :
    Except HubError (Nat × Hub) := do
  let _ ← h.auth u true
  if count > 255 then throw (.invalidRequest "count: expected u8")
  if count == 0 then throw .invalidCount
  if internal then return (h.nextInternal, { h with nextInternal := h.nextInternal + count })
  else return (h.nextExternal, { h with nextExternal := h.nextExternal + count })

/-- `GET /getcurrentaddressindices` (hub rule): the last reserved index of the vanilla
(internal) and the colored (external) keychain. -/
def currentAddressIndices (h : Hub) (u : HubUser) : Except HubError (Option Nat × Option Nat) := do
  let _ ← h.auth u false
  let last (n : Nat) : Option Nat := if n == 0 then none else some (n - 1)
  return (last h.nextInternal, last h.nextExternal)

/-- `POST /transferstatus` without a decision: the registered one, if any. -/
def getTransferStatus (h : Hub) (u : HubUser) (batchIdx : Nat) :
    Except HubError (Option TransferStatusInfo) := do
  let _ ← h.auth u false
  return h.transferStatus.lookup batchIdx

/-- `POST /transferstatus` with a decision (hub rules): cosigners only; the first decision
registered wins, and a different one fails with `TransferStatusMismatch`. -/
def setTransferStatus (h : Hub) (u : HubUser) (batchIdx : Nat) (accept : Bool) (now : Nat) :
    Except HubError (TransferStatusInfo × Hub) := do
  let some x ← h.auth u false | throw .forbidden
  match h.transferStatus.lookup batchIdx with
  | some s => if s.accepted == accept then return (s, h) else throw .transferStatusMismatch
  | none =>
    let s : TransferStatusInfo := { cosignerXpub := x, accepted := accept, registeredAt := now }
    return (s, { h with transferStatus := h.transferStatus ++ [(batchIdx, s)] })

end Hub

end Multisig

end Rgb.Lib
