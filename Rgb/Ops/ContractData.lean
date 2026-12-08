import Rgb.Ops.Stock

/-!
# Contract data

What a stash answers about one contract (`rgb-ops` `ContractData`): a snapshot of its visible
state, the rules it was issued under and its information; global values and allocations by
schema name or type, and the history of the operations a wallet took part in. Where rgb-ops or
rgb-consensus panics (a name or type the schema lacks, a history it cannot build) a reader fails
with the panic's message (`ContractError.panic`).
-/

namespace Rgb

/-- A read of a contract's data that fails (`ContractError`), or the panic rgb-ops, rgb-consensus
or rgb-schemas raises in its place. -/
inductive ContractError where
  /-- Never raised: no reader builds it. -/
  | fieldNameUnknown (name : String)
  /-- Never raised: the states rgb-lib reads are in memory, where a read cannot fail. -/
  | stateRead (details : String)
  /-- A panic, with its message. -/
  | panic (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- The Display text of an error; the message of a panic. -/
def ContractError.message : ContractError → String
  | .fieldNameUnknown n => s!"field name {n} is unknown to the contract schema"
  | .stateRead d => s!"unable to read the contract state: {d}"
  | .panic m => m

/-- Which allocations a query keeps, by seal and witness (`AssignmentsFilter`). -/
abbrev AssignmentsFilter := Outpoint → Option Txid → Bool

namespace AssignmentsFilter
def includeAll : AssignmentsFilter := fun _ _ => true
def exclude (f : AssignmentsFilter) : AssignmentsFilter := fun o w => !f o w
/-- The allocations on these outpoints (`Outpoint`, a set or a list of them). -/
def outpoints (os : List Outpoint) : AssignmentsFilter := fun o _ => os.contains o
/-- The allocations under these witnesses. -/
def witnesses (ts : List Txid) : AssignmentsFilter := fun _ w => w.any ts.contains
end AssignmentsFilter

/-- A contract's visible state in one read (`ContractStateSnapshot`). -/
structure ContractStateSnapshot where
  contractId : ContractId
  schemaId : SchemaId
  /-- Per schema global type, latest first, cut to the type's maximum. -/
  globals : List (GlobalStateType × List RevealedData)
  /-- Rights, then fungible, then data allocations, each with the witness it is reported under. -/
  allocations : List OutputAssignment
  witnessOrds : List (Txid × WitnessOrd)
  deriving Repr, Inhabited

namespace Stock

/-- The valid witnesses of a bundle, best first: by status, then txid. -/
def rankedWitnesses (s : Stock) (b : BundleId) : List (Txid × WitnessOrd) :=
  ((s.witnessIdsOf b).filterMap fun t => (s.ord? t).bind fun o =>
    if o.isValid then some (t, o) else none).mergeSort fun a b =>
      compare a.2 b.2 == .lt || (compare a.2 b.2 == .eq && compare a.1 b.1 != .gt)

/-- Read a contract's visible state (`contract_state`): a seal with its txid is one allocation
under its bundle's best valid witness; a witness-output seal one per valid witness. -/
def contractState (s : Stock) (cid : ContractId) : Except StockError ContractStateSnapshot := do
  let some g := s.genesis? cid | throw (.inconsistency (.contractAbsent cid))
  let some r := s.rules? g.schemaId | throw (.inconsistency (.contractAbsent cid))
  let rows := s.allocs.filter fun row => row.contractId == cid && s.rowVisible row
  let ranked (b : Option BundleId) := (b.map s.rankedWitnesses).getD []
  let assign (row : AllocRow) : List OutputAssignment :=
    match row.sealTxid with
    | some t => [⟨row.opout, ⟨t, row.vout⟩, row.state, (ranked row.bundleId).head?.map (·.1),
        row.bundleId⟩]
    | none => (ranked row.bundleId).map fun (t, _) =>
        ⟨row.opout, ⟨t, row.vout⟩, row.state, some t, row.bundleId⟩
  let kind (k : Nat) := rows.filter fun row => match row.state with
    | .void => k == 0
    | .amount _ => k == 1
    | .data _ => k == 2
  let globalBundles := (s.globals.filter (·.contractId == cid)).filterMap (·.bundleId)
  let bundles := (rows.filterMap (·.bundleId) ++ globalBundles).eraseDups
  return { contractId := cid, schemaId := g.schemaId
           globals := r.schema.globalTypes.keys.map fun ty => (ty, s.globalValues cid ty)
           allocations := ([0, 1, 2].flatMap kind).flatMap assign
           witnessOrds := (bundles.flatMap s.rankedWitnesses).eraseDups }

end Stock

/-- An entry of a contract's history (rgb-ops `ContractOp`; that name is the VM's here): one
type, the operations, the state (a sum for fungible state), the seals it went to, the witness. -/
structure HistoryOp where
  direction : OpDirection
  ty : AssignmentType
  opids : List OpId
  state : AllocatedState
  to : List Outpoint
  witness : Option WitnessInfo
  deriving DecidableEq, Repr, Inhabited

/-- A contract's state with its rules and information (`ContractData`). -/
structure ContractData where
  state : ContractStateSnapshot
  rules : SchemaRules
  info : ContractInfo
  deriving Repr, Inhabited

/-- The contract data of a contract (`contract_data`). -/
def Stock.contractData (s : Stock) (cid : ContractId) : Except StockError ContractData := do
  let state ← s.contractState cid
  let some r := s.rules? state.schemaId | throw (.inconsistency (.contractAbsent cid))
  let some g := s.genesis? cid | throw (.inconsistency (.contractAbsent cid))
  return ⟨state, r, ContractInfo.ofGenesis g⟩

/-- A sum of amounts, saturating at the largest `u64` (`Sum for Amount`). -/
def amountSum (xs : List UInt64) : UInt64 :=
  (min (xs.foldl (fun s x => s + x.toNat) 0) Bound.u64).toUInt64

namespace ContractData

def contractId (d : ContractData) : ContractId := d.state.contractId
def schema (d : ContractData) : Schema := d.rules.schema

/-- Values of a global type, latest first (`global_raw`): rgb-ops panics on a type the schema
lacks and on a value that does not decode as the type's semantic type. -/
def globalRaw (d : ContractData) (ty : GlobalStateType) :
    Except ContractError (List StrictValue) := do
  let some details := d.schema.globalTypes.find? ty
    | throw (.panic "cannot find type ID in schema global types")
  let some vals := d.state.globals.lookup ty
    | throw (.panic ("cannot find type ID in global state: " ++
        s!"UnknownType(UnknownGlobalStateType(GlobalStateType({ty.v})))"))
  vals.mapM fun v => if v.v.conforms details.globalStateSchema.semId then pure v.v
    else throw (.panic "unvalidated contract data in store")

/-- Values of a global type by its schema name (`global`). -/
def global (d : ContractData) (name : String) : Except ContractError (List StrictValue) := do
  let some ty := d.schema.globalType? name
    | throw (.panic "cannot find global with the given name")
  d.globalRaw ty

/-- An owned type by its schema name (`assignment_type`). -/
def assignmentType (d : ContractData) (name : String) : Except ContractError AssignmentType :=
  match d.schema.assignmentType? name with
  | some ty => pure ty
  | none => throw (.panic "cannot find assignment with the given name")

/-- Allocations of one state kind and type the filter includes (`extract_state`). -/
def ofKind (d : ContractData) (k : AllocatedState → Bool) (ty : AssignmentType)
    (f : AssignmentsFilter) : List OutputAssignment :=
  d.state.allocations.filter fun a => k a.state && a.opout.ty == ty && f a.outpoint a.witness

def isVoid : AllocatedState → Bool | .void => true | _ => false
def isAmount : AllocatedState → Bool | .amount _ => true | _ => false
def isData : AllocatedState → Bool | .data _ => true | _ => false

def rightsRaw (d : ContractData) := d.ofKind isVoid
def fungibleRaw (d : ContractData) := d.ofKind isAmount
def dataRaw (d : ContractData) := d.ofKind isData
def rights (d : ContractData) (name : String) (f : AssignmentsFilter) :=
  (d.assignmentType name).map (d.rightsRaw · f)
def fungible (d : ContractData) (name : String) (f : AssignmentsFilter) :=
  (d.assignmentType name).map (d.fungibleRaw · f)
def data (d : ContractData) (name : String) (f : AssignmentsFilter) :=
  (d.assignmentType name).map (d.dataRaw · f)

/-- Every allocation the filter includes (`allocations`). -/
def allocations (d : ContractData) (f : AssignmentsFilter) : List OutputAssignment :=
  d.state.allocations.filter fun a => f a.outpoint a.witness

def outpointAllocations (d : ContractData) (o : Outpoint) : List OutputAssignment :=
  d.allocations (AssignmentsFilter.outpoints [o])

/-- A witness and its status, when the snapshot knows it (`witness_info`). -/
def witnessInfo (d : ContractData) (t : Txid) : Option WitnessInfo :=
  (d.state.witnessOrds.lookup t).map (⟨t, ·⟩)

/-- The panic of `assert_eq!` on two assignment types. -/
def assertTypesFailed (a b : AssignmentType) : String :=
  s!"assertion `left == right` failed\n  left: AssignmentType({a})\n right: AssignmentType({b})"

/-- One op for a fungible set of allocations, which rgb-ops asserts share one type
(`reduce_to_ty`). -/
def fungibleOp (dir : OpDirection) (w : Option WitnessInfo) (as : List OutputAssignment) :
    Except ContractError HistoryOp := do
  let some ty := as.head?.map (·.opout.ty) | throw (.panic "empty list of allocations")
  if let some a := as.find? (·.opout.ty != ty) then
    throw (.panic (assertTypesFailed ty a.opout.ty))
  let sum := amountSum (as.map (·.state.amount?.getD 0))
  let opids := (OrdSet.ofList (as.map (·.opout.op))).toList
  return ⟨dir, ty, opids, .amount sum, (OrdSet.ofList (as.map (·.outpoint))).toList, w⟩

/-- One op per allocation (non-fungible state). -/
def nonFungibleOps (dir : OpDirection) (w : Option WitnessInfo)
    (as : List OutputAssignment) : List HistoryOp :=
  as.map fun a => ⟨dir, a.opout.ty, [a.opout.op], a.state, [a.outpoint], w⟩

/-- The history of one state kind (`operations`), in canonical order: allocations of a set go
by opout and seal, where rgb-ops iterates a hash set. -/
def operations (d : ContractData) (k : AllocatedState → Bool) (fungible : Bool)
    (outs wits : AssignmentsFilter) : Except ContractError (List HistoryOp) := do
  let as := (d.state.allocations.filter (k ·.state)).mergeSort fun a b =>
    compare a.opout b.opout == .lt || (a.opout == b.opout && compare a.outpoint b.outpoint != .gt)
  let ours := as.filter fun a => outs a.outpoint a.witness
  let theirs := as.filter fun a => wits a.outpoint a.witness
  if theirs.any (·.witness.isNone) then
    throw (.panic "all empty witnesses must be already filtered out by wallet.filter_witness()")
  let make (dir : OpDirection) (w : Option WitnessInfo) (xs : List OutputAssignment) :
      Except ContractError (List HistoryOp) :=
    if fungible then (fungibleOp dir w xs).map ([·]) else pure (nonFungibleOps dir w xs)
  let genesis := ours.filter (·.witness.isNone)
  let mut ops ← if genesis.isEmpty then pure [] else make .issued none genesis
  let ids := (OrdSet.ofList (theirs.filterMap (·.witness) ++ ours.filterMap (·.witness))).toList
  for t in ids do
    let some w := d.witnessInfo t
      | throw (.panic "witness id was returned from the contract state above, so it must be there")
    let our := ours.filter (·.witness == some t)
    let all := theirs.filter (·.witness == some t)
    if !all.isEmpty then
      let ext := all.filter fun a => !our.any (·.sameAs a)
      if !ext.isEmpty then ops := ops ++ (← make .sent (some w) ext)
    else ops := ops ++ (← make .received (some w) our)
  return ops

/-- The history from a wallet's point of view (`history`): fungible, rights, then data
operations; `outs` keeps the wallet's allocations, `wits` those of its witnesses. -/
def history (d : ContractData) (outs wits : AssignmentsFilter) :
    Except ContractError (List HistoryOp) := do
  let f ← d.operations isAmount true outs wits
  let r ← d.operations isVoid false outs wits
  let x ← d.operations isData false outs wits
  return f ++ r ++ x

end ContractData

end Rgb
