import Rgb.Ops.Stock

/-!
# Contract and transition builders (`rgb-ops` `contract::builder`)

Wallets make a genesis and its transitions through builders. State is named by its field in
the schema; a global or metadata value must pass the strict-types check of the semantic type
the schema declares for it, and owned state must be of the kind the schema gives its type.
Completion sorts the assignments of each type by seal, keeping repeated seals in the order
they were added. A contract builder validates the genesis it issues; a transition builder
starts from the largest nonce, and its completion checks nothing against the schema.

A name, or a type number of metadata or state, the schema lacks makes the builder panic, and so
does completing a transition without inputs: the model returns these as `BuilderFailure.panic`
with the message.
-/

namespace Rgb

/-- Why a metadata value is refused (`MetadataError`). -/
inductive MetadataError where
  | alreadyExists (t : MetaType)
  | tooManyValues
  deriving DecidableEq, Repr

/-- Builder errors (`BuilderError`). -/
inductive BuilderError where
  | metadataInvalid (e : MetadataError)
  /-- Never raised: a name the schema lacks panics. -/
  | invalidStateField (name : String)
  | invalidStateType (t : AssignmentType)
  /-- Never raised. -/
  | invalidLayer1 (l : Layer1)
  /-- The strict encoding of a value takes more than 65 535 bytes (`SerializeError`). -/
  | strictEncode
  /-- A value is not of the semantic type the schema declares (`decode::Error`). -/
  | reify (sem : SemId)
  /-- A confined collection is full (`confinement::Error::Oversize`). -/
  | confinement (len max : Nat)
  /-- Never raised. -/
  | inconsistency (i : Inconsistency)
  | contractInconsistency (e : ValidationError)
  deriving DecidableEq, Repr

/-- The Display text of a metadata error. -/
def MetadataError.message : MetadataError → String
  | .alreadyExists t => s!"value of metadata type #{t} is already set."
  | .tooManyValues => "too many metadata values."

/-- The Display text of a builder error. A value the strict-types check refuses and a genesis
that does not validate have the model's texts, where rgb-ops shows the decoder's or the
validator's error. -/
def BuilderError.message : BuilderError → String
  | .metadataInvalid e => e.message
  | .invalidStateField n => s!"unknown owned state name `{n}`."
  | .invalidStateType t => s!"state `{t}` provided to the builder has invalid type."
  | .invalidLayer1 l => s!"{l} is not supported by the contract genesis."
  | .strictEncode => "invalid input parameter"
  | .reify sem => s!"the value is not of the semantic type {reprStr sem}"
  | .confinement len max =>
    s!"operation results in collection size {len} exceeding {max}, which is prohibited"
  | .inconsistency _ => ""
  | .contractInconsistency e => reprStr e

/-- How a builder call ends without a result: a stash error of the stock entry points, a
builder error, or a panic with its message. -/
inductive BuilderFailure where
  | stock (e : StockError)
  | error (e : BuilderError)
  | panic (msg : String)
  deriving DecidableEq, Repr

abbrev Built (α : Type) := Except BuilderFailure α

/-- The strict encoding of the value takes more than `max` bytes. Only values with unbounded
parts can: terms, token data, reserve proofs and raw bytes. -/
def StrictValue.serializedOver (v : StrictValue) (max : Nat) : Bool :=
  match v with
  | .contractTerms t => t.strictLen > max
  | .tokenData t => t.strictLen > max
  | .burnMeta m => 2 + (m.burnProofs.map (·.strictLen)).sum > max
  | .issueMeta m => 2 + (m.reserves.map (·.strictLen)).sum > max
  | .raw _ b => b.length > max
  | _ => false

namespace Builder

/-- A confined push or insert, refused once the collection holds `max` items, whether or not
the key is already there. -/
def confined (size max : Nat) : Built Unit :=
  if size ≥ max then .error (.error (.confinement (size + 1) max)) else .ok ()

/-- `to_strict_serialized::<u16::MAX>`. -/
def serialize (v : StrictValue) : Built RevealedData :=
  if v.serializedOver Bound.u16 then .error (.error .strictEncode) else .ok ⟨v⟩

/-- Append to the assignments of a type: 65 535 of a type, 255 types. -/
def push {α : Type} (m : OrdMap AssignmentType (List α)) (t : AssignmentType) (a : α) :
    Built (OrdMap AssignmentType (List α)) :=
  match m.find? t with
  | some l => do confined l.length Bound.u16; return m.insert t (l ++ [a])
  | none => do confined m.size Bound.u8; return m.insert t [a]

def panicIfNone {α : Type} (o : Option α) (msg : String) : Built α :=
  match o with
  | some a => .ok a
  | none => .error (.panic msg)

end Builder

/-- The state an operation builder collects (`OperationBuilder`). -/
structure OperationBuilder (σ : Type) where
  schema : Schema
  globals : GlobalState := {}
  metadata : Metadata := {}
  rights : OrdMap AssignmentType (List (BuilderSeal σ)) := {}
  fungible : OrdMap AssignmentType (List (BuilderSeal σ × RevealedValue)) := {}
  data : OrdMap AssignmentType (List (BuilderSeal σ × RevealedData)) := {}
  deriving Inhabited

namespace OperationBuilder

open Builder

variable {σ : Type} [Ord σ]

def assignmentType (b : OperationBuilder σ) (name : String) : Built AssignmentType :=
  panicIfNone (b.schema.assignmentType? name) "cannot find assignment with the given name"

def globalType (b : OperationBuilder σ) (name : String) : Built GlobalStateType :=
  panicIfNone (b.schema.globalType? name) "cannot find global with the given name"

def metaType (b : OperationBuilder σ) (name : String) : Built MetaType :=
  panicIfNone (b.schema.metaType? name) "cannot find meta with the given name"

def stateSchema (b : OperationBuilder σ) (t : AssignmentType) : Built OwnedStateSchema :=
  panicIfNone ((b.schema.ownedTypes.find? t).map (·.ownedStateSchema))
    "schema should support the assignment type: must be checked by the constructor"

/-- `add_metadata_raw`: serialized, its schema, the strict-types check, then `add_value`. -/
def addMetadataRaw (b : OperationBuilder σ) (t : MetaType) (v : StrictValue) :
    Built (OperationBuilder σ) := do
  let d ← serialize v
  let sem ← panicIfNone ((b.schema.metaTypes.find? t).map (·.semId))
    "schema should support the meta type: must be checked by the constructor"
  if !v.conforms sem then throw (.error (.reify sem))
  if b.metadata.contains t then throw (.error (.metadataInvalid (.alreadyExists t)))
  if b.metadata.size ≥ Bound.u8 then throw (.error (.metadataInvalid .tooManyValues))
  return { b with metadata := b.metadata.insert t d }

def addMetadata (b : OperationBuilder σ) (name : String) (v : StrictValue) :
    Built (OperationBuilder σ) := do
  b.addMetadataRaw (← b.metaType name) v

/-- `add_global_state_raw`: serialized, its schema, the strict-types check, then `add_state`
(no occurrence or `max_items` check). -/
def addGlobalStateRaw (b : OperationBuilder σ) (t : GlobalStateType) (v : StrictValue) :
    Built (OperationBuilder σ) := do
  let d ← serialize v
  let sem ← panicIfNone ((b.schema.globalTypes.find? t).map (·.globalStateSchema.semId))
    "schema should support the global state type: must be checked by the constructor"
  if !v.conforms sem then throw (.error (.reify sem))
  match b.globals.find? t with
  | some vs =>
    confined vs.length Bound.u16
    return { b with globals := b.globals.insert t (vs ++ [d]) }
  | none =>
    confined b.globals.size Bound.u8
    return { b with globals := b.globals.insert t [d] }

def addGlobalState (b : OperationBuilder σ) (name : String) (v : StrictValue) :
    Built (OperationBuilder σ) := do
  b.addGlobalStateRaw (← b.globalType name) v

def addRightsRaw (b : OperationBuilder σ) (t : AssignmentType) (s : BuilderSeal σ) :
    Built (OperationBuilder σ) := do
  if (← b.stateSchema t) != .declarative then throw (.error (.invalidStateType t))
  let rights ← push b.rights t s
  return { b with rights }

def addFungibleStateRaw (b : OperationBuilder σ) (t : AssignmentType) (s : BuilderSeal σ)
    (v : UInt64) : Built (OperationBuilder σ) := do
  if (← b.stateSchema t) != .fungible .unsigned64Bit then throw (.error (.invalidStateType t))
  let fungible ← push b.fungible t (s, ⟨v⟩)
  return { b with fungible }

def addDataRaw (b : OperationBuilder σ) (t : AssignmentType) (s : BuilderSeal σ)
    (d : RevealedData) : Built (OperationBuilder σ) := do
  let .structured _ ← b.stateSchema t | throw (.error (.invalidStateType t))
  let data ← push b.data t (s, d)
  return { b with data }

def addRights (b : OperationBuilder σ) (name : String) (s : BuilderSeal σ) :
    Built (OperationBuilder σ) := do
  b.addRightsRaw (← b.assignmentType name) s

def addFungibleState (b : OperationBuilder σ) (name : String) (s : BuilderSeal σ) (v : UInt64) :
    Built (OperationBuilder σ) := do
  b.addFungibleStateRaw (← b.assignmentType name) s v

/-- `add_data`: the value is serialized before the name is looked up; no strict-types check. -/
def addData (b : OperationBuilder σ) (name : String) (s : BuilderSeal σ) (v : StrictValue) :
    Built (OperationBuilder σ) := do
  let d ← serialize v
  b.addDataRaw (← b.assignmentType name) s d

def addOwnedStateRaw (b : OperationBuilder σ) (t : AssignmentType) (s : BuilderSeal σ) :
    AllocatedState → Built (OperationBuilder σ)
  | .void => b.addRightsRaw t s
  | .amount v => b.addFungibleStateRaw t s v
  | .data d => b.addDataRaw t s d

/-- Sort by seal, keeping the order of equal seals. -/
def sortBySeal {α : Type} (l : List (BuilderSeal σ × α)) : List (BuilderSeal σ × α) :=
  l.mergeSort fun a b => compare a.1 b.1 != .gt

/-- The assignments on completion: each type's sorted by seal, the types in order. -/
def assignments (b : OperationBuilder σ) : Assignments σ :=
  OrdMap.ofList <|
    b.fungible.toList.map (fun (t, l) => (t, .fungible (sortBySeal l))) ++
    b.data.toList.map (fun (t, l) => (t, .structured (sortBySeal l))) ++
    b.rights.toList.map (fun (t, l) => (t, .declarative (l.mergeSort (compare · · != .gt))))

end OperationBuilder

/-- `ContractBuilder`: an operation builder for genesis seals, the rules and the issuer. -/
structure ContractBuilder where
  builder : OperationBuilder GenesisSeal
  rules : SchemaRules
  issuer : Identity
  chainNet : ChainNet
  deriving Inhabited

namespace ContractBuilder

/-- `ContractBuilder::with`. -/
def of (issuer : Identity) (rules : SchemaRules) (chainNet : ChainNet) : ContractBuilder :=
  ⟨{ schema := rules.schema }, rules, issuer, chainNet⟩

def lift (c : ContractBuilder)
    (f : OperationBuilder GenesisSeal → Built (OperationBuilder GenesisSeal)) :
    Built ContractBuilder := do
  let builder ← f c.builder
  return { c with builder }

variable (c : ContractBuilder)
def addMetadata (name : String) (v : StrictValue) := c.lift (·.addMetadata name v)
def addMetadataRaw (t : MetaType) (v : StrictValue) := c.lift (·.addMetadataRaw t v)
def addGlobalState (name : String) (v : StrictValue) := c.lift (·.addGlobalState name v)
def addGlobalStateRaw (t : GlobalStateType) (v : StrictValue) := c.lift (·.addGlobalStateRaw t v)
def addRights (name : String) (s : BuilderSeal GenesisSeal) := c.lift (·.addRights name s)
def addRightsRaw (t : AssignmentType) (s : BuilderSeal GenesisSeal) := c.lift (·.addRightsRaw t s)
def addFungibleState (name : String) (s : BuilderSeal GenesisSeal) (v : UInt64) :=
  c.lift (·.addFungibleState name s v)
def addFungibleStateRaw (t : AssignmentType) (s : BuilderSeal GenesisSeal) (v : UInt64) :=
  c.lift (·.addFungibleStateRaw t s v)
def addData (name : String) (s : BuilderSeal GenesisSeal) (v : StrictValue) :=
  c.lift (·.addData name s v)
def addDataRaw (t : AssignmentType) (s : BuilderSeal GenesisSeal) (d : RevealedData) :=
  c.lift (·.addDataRaw t s d)

/-- `issue_contract_raw`: the genesis at `timestamp`, as a contract consignment validated with
the dumb resolver on the builder's chain network. -/
def issueContractRaw (timestamp : Int) : Built ValidConsignment := do
  let b := c.builder
  let g : Genesis :=
    { schemaId := b.schema.schemaId, timestamp, issuer := c.issuer, chainNet := c.chainNet
      metadata := b.metadata, globals := b.globals, assignments := b.assignments }
  let con : Consignment := { transfer := false, genesis := g }
  match con.validate false c.rules .dumb { chainNet := c.chainNet } with
  | .error e => throw (.error (.contractInconsistency e))
  | .ok v => return v

end ContractBuilder

/-- `TransitionBuilder`: inputs with their state, at most 65 535. -/
structure TransitionBuilder where
  contractId : ContractId
  builder : OperationBuilder GraphSeal
  nonce : UInt64 := 0xFFFFFFFFFFFFFFFF
  transitionType : TransitionType
  inputs : OrdMap Opout AllocatedState := {}
  deriving Inhabited

namespace TransitionBuilder

open Builder

/-- `TransitionBuilder::with`. -/
def ofType (cid : ContractId) (schema : Schema) (tt : TransitionType) : TransitionBuilder :=
  { contractId := cid, builder := { schema }, transitionType := tt }

/-- `named_transition`. -/
def named (cid : ContractId) (schema : Schema) (name : String) : Built TransitionBuilder := do
  let tt ← panicIfNone (schema.transitionType? name) "cannot find transition with the given name"
  return ofType cid schema tt

def lift (t : TransitionBuilder)
    (f : OperationBuilder GraphSeal → Built (OperationBuilder GraphSeal)) :
    Built TransitionBuilder := do
  let builder ← f t.builder
  return { t with builder }

variable (t : TransitionBuilder)
def setNonce (n : UInt64) : TransitionBuilder := { t with nonce := n }
def hasInputs : Bool := !t.inputs.isEmpty

/-- `add_input`: refused once 65 535 inputs are there, even for one of them. -/
def addInput (o : Opout) (st : AllocatedState) : Built TransitionBuilder := do
  confined t.inputs.size Bound.u16
  return { t with inputs := t.inputs.insert o st }

def addMetadata (name : String) (v : StrictValue) := t.lift (·.addMetadata name v)
def addMetadataRaw (ty : MetaType) (v : StrictValue) := t.lift (·.addMetadataRaw ty v)
def addGlobalState (name : String) (v : StrictValue) := t.lift (·.addGlobalState name v)
def addRights (name : String) (s : BuilderSeal GraphSeal) := t.lift (·.addRights name s)
def addRightsRaw (ty : AssignmentType) (s : BuilderSeal GraphSeal) := t.lift (·.addRightsRaw ty s)
def addFungibleState (name : String) (s : BuilderSeal GraphSeal) (v : UInt64) :=
  t.lift (·.addFungibleState name s v)
def addFungibleStateRaw (ty : AssignmentType) (s : BuilderSeal GraphSeal) (v : UInt64) :=
  t.lift (·.addFungibleStateRaw ty s v)
def addData (name : String) (s : BuilderSeal GraphSeal) (v : StrictValue) :=
  t.lift (·.addData name s v)
def addDataRaw (ty : AssignmentType) (s : BuilderSeal GraphSeal) (d : RevealedData) :=
  t.lift (·.addDataRaw ty s d)
def addOwnedStateRaw (ty : AssignmentType) (s : BuilderSeal GraphSeal) (st : AllocatedState) :=
  t.lift (·.addOwnedStateRaw ty s st)

/-- `complete_transition`: no schema check; without inputs the input set panics. -/
def completeTransition : Built Transition := do
  if t.inputs.isEmpty then throw (.panic
    "collection size mismatch, use try_from instead: Undersize { len: 0, min_len: 1 }")
  return { contractId := t.contractId, nonce := t.nonce, transitionType := t.transitionType
           metadata := t.builder.metadata, globals := t.builder.globals
           inputs := ⟨t.inputs.keys⟩, assignments := t.builder.assignments }

end TransitionBuilder

namespace Stock

/-- `contract_builder`: the rules of a stored schema. -/
def contractBuilder (s : Stock) (issuer : Identity) (schemaId : SchemaId) (chainNet : ChainNet) :
    Built ContractBuilder :=
  match s.rules? schemaId with
  | some r => .ok (ContractBuilder.of issuer r chainNet)
  | none => .error (.stock (.inconsistency (.schemaAbsent schemaId)))

/-- The schema of a stored contract (`contract_schema_rules`). -/
def contractSchema (s : Stock) (cid : ContractId) : Built Schema :=
  match (s.genesis? cid).bind (s.rules? ·.schemaId) with
  | some r => .ok r.schema
  | none => .error (.stock (.inconsistency (.contractAbsent cid)))

/-- `transition_builder`: the contract, then the transition name. -/
def transitionBuilder (s : Stock) (cid : ContractId) (name : String) : Built TransitionBuilder := do
  TransitionBuilder.named cid (← s.contractSchema cid) name

/-- `transition_builder_raw`: any transition type. -/
def transitionBuilderRaw (s : Stock) (cid : ContractId) (tt : TransitionType) :
    Built TransitionBuilder := do
  return TransitionBuilder.ofType cid (← s.contractSchema cid) tt

end Stock

end Rgb
