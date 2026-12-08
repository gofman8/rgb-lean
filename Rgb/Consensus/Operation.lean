import Rgb.Consensus.Seal
import Rgb.Stl.Value

/-!
# Contract operations

A contract is a graph of operations. Genesis creates the contract and its first
state; each state transition spends owned state of earlier operations (its
inputs) and assigns new owned state to seals. Every operation may also add
global state (contract-wide data) and metadata (data for its validation script
only). There are no state extensions.

All state is revealed: amounts and data are always visible to whoever validates
the operation. Only seals can be concealed.
-/

namespace Rgb

/-- Kind of owned state. -/
inductive StateType where
  | void
  | fungible
  | structured
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Fungible state: a 64-bit unsigned amount (`RevealedValue`, `FungibleState::Bits64`). -/
structure RevealedValue where
  v : UInt64
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

/-- Structured state: strict-encoded data, at most 65535 bytes (`RevealedData`). -/
structure RevealedData where
  v : StrictValue
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Metadata value (`MetaValue`, a `SmallBlob`). -/
abbrev MetaValue := RevealedData

/-- Owned state of any kind (`RevealedState`). -/
inductive RevealedState where
  | void
  | fungible (v : RevealedValue)
  | structured (d : RevealedData)
  deriving DecidableEq, Hashable, Repr, Inhabited

def RevealedState.stateType : RevealedState → StateType
  | .void => .void
  | .fungible _ => .fungible
  | .structured _ => .structured

def RevealedState.amount? : RevealedState → Option UInt64
  | .fungible v => some v.v
  | _ => none

instance : Encode RevealedValue := ⟨fun v => encode v.v⟩
instance : Encode RevealedData := ⟨fun d => encode d.v⟩
instance : Encode RevealedState := ⟨fun
  | .void => "V"
  | .fungible v => "F" ++ encode v
  | .structured d => "D" ++ encode d⟩

/-- The owned state of one assignment type: 1 to 65535 assignments of one kind
(`TypedAssigns`). A declarative assignment carries no data (`VoidState`). -/
inductive TypedAssigns (σ : Type) where
  | declarative (items : List (BuilderSeal σ))
  | fungible (items : List (BuilderSeal σ × RevealedValue))
  | structured (items : List (BuilderSeal σ × RevealedData))
  deriving DecidableEq, Repr, Inhabited

namespace TypedAssigns
variable {σ : Type}

def stateType : TypedAssigns σ → StateType
  | .declarative _ => .void
  | .fungible _ => .fungible
  | .structured _ => .structured

/-- Every assignment as a seal and its state, in order. -/
def items : TypedAssigns σ → List (BuilderSeal σ × RevealedState)
  | .declarative l => l.map (·, .void)
  | .fungible l => l.map fun (s, v) => (s, .fungible v)
  | .structured l => l.map fun (s, d) => (s, .structured d)

def len (a : TypedAssigns σ) : Nat := a.items.length

def seals (a : TypedAssigns σ) : List (BuilderSeal σ) := a.items.map (·.1)

def at? (a : TypedAssigns σ) (no : Nat) : Option (BuilderSeal σ × RevealedState) := a.items[no]?

def mapSeals {τ : Type} (f : BuilderSeal σ → BuilderSeal τ) : TypedAssigns σ → TypedAssigns τ
  | .declarative l => .declarative (l.map f)
  | .fungible l => .fungible (l.map fun (s, v) => (f s, v))
  | .structured l => .structured (l.map fun (s, d) => (f s, d))

def amounts (a : TypedAssigns σ) : List UInt64 := a.items.filterMap (·.2.amount?)

end TypedAssigns

/-- Owned state of an operation by assignment type (`SmallOrdMap`, up to 65535 types). -/
abbrev Assignments (σ : Type) := OrdMap AssignmentType (TypedAssigns σ)

/-- Global state added by an operation: 1 to 65535 values per type, up to 255
types (`GlobalState`, `GlobalValues`). -/
abbrev GlobalState := OrdMap GlobalStateType (List RevealedData)

/-- Metadata of an operation: one value per type, up to 255 types (`Metadata`). -/
abbrev Metadata := OrdMap MetaType MetaValue

/-- Issuer identity: ASCII printable, 1 to 4096 chars; never checked by consensus. -/
structure Identity where
  s : String := "ssi:anonymous"
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

def Identity.valid (i : Identity) : Bool :=
  let cs := i.s.toList
  1 ≤ cs.length && cs.length ≤ 4096 && cs.all Charset.isAsciiPrintable

/-- How seals are closed: the commitment goes into the first `OP_RETURN` or
taproot output of the witness (`SealClosingStrategy`, the only value). -/
inductive SealClosingStrategy where
  | firstOpretOrTapret
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

instance : Encode SealClosingStrategy := ⟨fun | .firstOpretOrTapret => encode (0 : Nat)⟩

/-- Longest name of a secret key, in UTF-8 bytes: the public key holds the whole name. -/
def maxSignerLen : Nat := 31

/-- Compressed public key (33 bytes) of a named secret key: `0x02`, the name's length, its
bytes and zero padding, so distinct names of at most `maxSignerLen` bytes have distinct keys. -/
def pubkeyOf (signer : String) : Bytes :=
  let b := Bytes.ofString signer
  0x02 :: b.length.toUInt8 :: (b ++ List.replicate maxSignerLen 0).take maxSignerLen

/-- A 64-byte compact ECDSA signature attached to a transition; not part of its
id. The model keeps the signing key's name and the signed digest. -/
structure Signature where
  signer : String
  msg : Digest
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Sign a digest with a named key. -/
def Signature.sign (signer : String) (msg : Digest) : Signature := ⟨signer, msg⟩

/-- The encodings of a named key that `PublicKey::from_slice` reads: compressed (`pubkeyOf`),
uncompressed (`0x04`, x, y) and hybrid (`0x06`, x, y), x the compressed key's last 32 bytes and
y zero. -/
def pubkeyEncodings (signer : String) : List Bytes :=
  let xy := (pubkeyOf signer).drop 1 ++ List.replicate 32 0
  [pubkeyOf signer, 0x04 :: xy, 0x06 :: xy]

/-- ECDSA verification: the signature is by the key `pubkey` encodes, over `msg`; a key whose
name the public key cannot hold signs nothing. -/
def Signature.verify (sig : Signature) (pubkey : Bytes) (msg : Digest) : Bool :=
  (Bytes.ofString sig.signer).length ≤ maxSignerLen &&
    (pubkeyEncodings sig.signer).contains pubkey && sig.msg == msg

structure Genesis where
  ffv : Ffv := {}
  schemaId : SchemaId
  timestamp : Int
  issuer : Identity := {}
  chainNet : ChainNet
  sealClosingStrategy : SealClosingStrategy := .firstOpretOrTapret
  metadata : Metadata := {}
  globals : GlobalState := {}
  assignments : Assignments GenesisSeal := {}
  deriving DecidableEq, Repr, Inhabited

structure Transition where
  ffv : Ffv := {}
  contractId : ContractId
  nonce : UInt64 := 0xFFFFFFFFFFFFFFFF
  transitionType : TransitionType
  metadata : Metadata := {}
  globals : GlobalState := {}
  /-- Spent owned state: 1 to 65535 opouts, an ordered set (`Inputs`). -/
  inputs : OrdSet Opout
  assignments : Assignments GraphSeal := {}
  signature : Option Signature := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Operation ids

The id commits to: version, nonce, type (for genesis: schema id, timestamp,
issuer, chain net and closing strategy; for a transition: contract id and
transition type), the strict hash of the metadata, and the merkle roots of global
state, inputs and assignments. An assignment commits to its type, its state and its
*concealed* seal, so concealing or revealing a seal never changes the id. The
signature is not committed. -/

/-- Commitment leaf of an assignment: type, state and concealed seal. -/
def assignmentLeaves {σ : Type} [SealKind σ] (a : Assignments σ) : List String :=
  a.toList.flatMap fun (ty, ta) =>
    ta.items.map fun (s, st) => encode ty ++ encode st ++ encode s.toSecret

def globalLeaves (g : GlobalState) : List String :=
  g.toList.flatMap fun (ty, vals) => vals.map fun v => encode ty ++ encode v

def metadataCommit (m : Metadata) : String :=
  encode (m.toList.map fun (k, v) => encode k ++ encode v)

def Genesis.id (g : Genesis) : OpId :=
  ⟨Digest.of Tag.operation
    [encode g.ffv, encode (0xFFFFFFFFFFFFFFFF : UInt64), "G",
      encode g.schemaId, encode g.timestamp, encode g.issuer.s, encode g.chainNet,
      encode g.sealClosingStrategy, metadataCommit g.metadata, encode (globalLeaves g.globals),
      encode ([] : List String), encode (assignmentLeaves g.assignments)]⟩

def Genesis.contractId (g : Genesis) : ContractId := ⟨g.id.d⟩

def Transition.id (t : Transition) : OpId :=
  ⟨Digest.of Tag.operation
    [encode t.ffv, encode t.nonce, "T", encode t.contractId, encode t.transitionType,
      metadataCommit t.metadata, encode (globalLeaves t.globals), encode t.inputs,
      encode (assignmentLeaves t.assignments)]⟩

/-- Either kind of operation, with seals of transitions (`Operation`). -/
inductive Operation where
  | genesis (g : Genesis)
  | transition (t : Transition)
  deriving DecidableEq, Repr, Inhabited

/-- Operation type as the schema sees it (`OpFullType`). -/
inductive OpFullType where
  | genesis
  | transition (ty : TransitionType)
  deriving DecidableEq, Ord, Hashable, Repr, Inhabited

namespace Operation

def id : Operation → OpId
  | genesis g => g.id
  | transition t => t.id

def contractId : Operation → ContractId
  | genesis g => g.contractId
  | transition t => t.contractId

def fullType : Operation → OpFullType
  | genesis _ => .genesis
  | transition t => .transition t.transitionType

/-- Genesis has nonce `u64::MAX`. -/
def nonce : Operation → UInt64
  | genesis _ => 0xFFFFFFFFFFFFFFFF
  | transition t => t.nonce

def metadata : Operation → Metadata
  | genesis g => g.metadata
  | transition t => t.metadata

def globals : Operation → GlobalState
  | genesis g => g.globals
  | transition t => t.globals

def inputs : Operation → List Opout
  | genesis _ => []
  | transition t => t.inputs.toList

/-- Assignments with genesis seals turned into graph seals (`transmutate_seals`). -/
def assignments : Operation → Assignments GraphSeal
  | genesis g => g.assignments.mapValues (TypedAssigns.mapSeals BuilderSeal.toGraph)
  | transition t => t.assignments

/-- The opouts an operation creates. -/
def opouts (op : Operation) : List Opout :=
  op.assignments.toList.flatMap fun (ty, ta) =>
    (List.range ta.len).map fun no => ⟨op.id, ty, no.toUInt16⟩

/-- The state at an opout of this operation, with its seal. -/
def stateAt? (op : Operation) (o : Opout) : Option (BuilderSeal GraphSeal × RevealedState) :=
  if o.op != op.id then none
  else (op.assignments.find? o.ty).bind (·.at? o.no.toNat)

end Operation

/-! ## Disclosure

What an operation reveals beyond its id (`OpDisclose`): the concealed form of each revealed
seal and the state of each assignment, by type and position; void state is listed nowhere.
Its tagged hash changes when a seal is revealed or concealed, where the id does not. -/

/-- Hash of the revealed part of an operation or a bundle (`DiscloseHash`). -/
structure DiscloseHash where
  d : Digest
  deriving DecidableEq, Ord, Hashable, Inhabited, Repr

instance : Encode DiscloseHash := ⟨fun h => encode h.d⟩

/-- An assignment by its type and position (`AssignmentIndex`). -/
structure AssignmentIndex where
  ty : AssignmentType
  pos : UInt16
  deriving DecidableEq, Ord, Repr, Inhabited

instance : Encode AssignmentIndex := ⟨fun i => encField (encode i.ty ++ encode i.pos)⟩

/-- The revealed part of an operation (`OpDisclose`), each map in `AssignmentIndex` order. -/
structure OpDisclose where
  id : OpId
  seals : List (AssignmentIndex × SecretSeal)
  fungible : List (AssignmentIndex × RevealedValue)
  data : List (AssignmentIndex × RevealedData)
  deriving DecidableEq, Repr, Inhabited

/-- Disclose an operation (`Operation::disclose`), genesis seals as graph seals (`flat`). -/
def Operation.disclose (op : Operation) : OpDisclose :=
  let items := op.assignments.toList.flatMap fun (ty, ta) =>
    ta.items.zipIdx.map fun ((bs, st), pos) => ((⟨ty, pos.toUInt16⟩ : AssignmentIndex), bs, st)
  { id := op.id
    seals := items.filterMap fun (i, bs, _) => bs.revealed?.map fun s => (i, s.conceal)
    fungible := items.filterMap fun (i, _, st) => match st with
      | .fungible v => some (i, v)
      | _ => none
    data := items.filterMap fun (i, _, st) => match st with
      | .structured d => some (i, d)
      | _ => none }

/-- The disclose hash (`commit_id`, tag `urn:lnp-bp:rgb:disclose#2024-02-16`). -/
def OpDisclose.commitId (d : OpDisclose) : DiscloseHash :=
  ⟨Digest.of Tag.disclose [encode d.id, encode d.seals, encode d.fungible, encode d.data]⟩

def Operation.discloseHash (op : Operation) : DiscloseHash := op.disclose.commitId
def Genesis.disclose (g : Genesis) : OpDisclose := (Operation.genesis g).disclose
def Genesis.discloseHash (g : Genesis) : DiscloseHash := g.disclose.commitId
def Transition.disclose (t : Transition) : OpDisclose := (Operation.transition t).disclose
def Transition.discloseHash (t : Transition) : DiscloseHash := t.disclose.commitId

/-! ## Strict-encoded sizes

As rgb-consensus encodes a transition: maps and lists after a count as wide as their bound needs
(`Tiny` 1 byte, `Small` and `U16` 2), enums and options after a tag byte. -/

section
open StrictLen

/-- A transition seal: its `TxPtr` (a tag, then the txid it names), vout and blinding. -/
def GraphSeal.strictLen (s : GraphSeal) : Nat :=
  (match s.txptr with | .witnessTx => 1 | .txid _ => 33) + 4 + 8

/-- A seal revealed or concealed (32 bytes), after its tag. -/
def BuilderSeal.strictLenWith {σ : Type} (f : σ → Nat) : BuilderSeal σ → Nat
  | .revealed s => 1 + f s
  | .concealed _ => 33

/-- A data value: a `SmallBlob` of its value's strict encoding. -/
def RevealedData.strictLen (d : RevealedData) : Nat := prefixed Bound.u16 d.v.strictLen

/-- The assignments of one type: tag, count, then each seal and state (fungible state is a
tagged `u64`). -/
def TypedAssigns.strictLenWith {σ : Type} (f : σ → Nat) : TypedAssigns σ → Nat
  | .declarative xs => 1 + prefixed Bound.u16 (xs.map (BuilderSeal.strictLenWith f)).sum
  | .fungible xs => 1 + prefixed Bound.u16 (xs.map fun (s, _) => s.strictLenWith f + 9).sum
  | .structured xs =>
    1 + prefixed Bound.u16 (xs.map fun (s, d) => s.strictLenWith f + d.strictLen).sum

/-- The size of a transition's strict encoding (`to_strict_serialized`): version, contract id,
nonce, type, metadata, globals, inputs (36 bytes each), assignments and signature. -/
def Transition.strictLen (t : Transition) : Nat :=
  2 + 32 + 8 + 2
    + prefixed Bound.u8 (t.metadata.toList.map fun (_, v) => 2 + v.strictLen).sum
    + prefixed Bound.u8 (t.globals.toList.map fun (_, vs) =>
        2 + prefixed Bound.u16 (vs.map (·.strictLen)).sum).sum
    + prefixed Bound.u16 (36 * t.inputs.size)
    + prefixed Bound.u16 (t.assignments.toList.map fun (_, ta) =>
        2 + ta.strictLenWith GraphSeal.strictLen).sum
    + opt (fun _ => 64) t.signature

end

end Rgb
