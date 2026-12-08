import Rgb.Ops.Witness
import Rgb.Ops.State
import Rgb.Consensus.SchemaDef

/-!
# The stash (`Stock`)

Everything a wallet knows about its contracts: imported schemas, geneses,
bundles, witnesses with their status, revealed secret seals, and indexes from
outputs and secret seals to opouts. State is never marked spent here: whether an
allocation is spent is decided by the wallet's own UTXO set.

State is *visible* when the bundle that created it has a stored witness that is
not archived and, for owned state, its operation is not marked invalid. A
witness-output seal lands on the same output index of every witness of its
bundle. When a witness becomes archived (reorg, replacement) the operations of
bundles left without a valid witness, and everything built on them, become
invalid. A witness that becomes valid, or an accepted consignment revealing an
invalid operation, revalidates from the operations of those bundles, then from the
invalid children of each operation found valid; an operation the walk does not
reach stays invalid.
-/

namespace Rgb

/-- Owned state as stored: the seal as defined (no txid: an output of the witness). -/
structure AllocRow where
  contractId : ContractId
  opout : Opout
  sealTxid : Option Txid
  vout : UInt32
  bundleId : Option BundleId
  state : AllocatedState
  deriving DecidableEq, Repr, Inhabited

/-- Global state as stored. -/
structure GlobalRow where
  contractId : ContractId
  ty : GlobalStateType
  ord : GlobalOrd
  value : RevealedData
  bundleId : Option BundleId
  deriving DecidableEq, Repr, Inhabited

/-- Missing or contradictory references (`Inconsistency`). -/
inductive Inconsistency where
  | contractAbsent (c : ContractId)
  | schemaAbsent (s : SchemaId)
  | witnessAbsent (t : Txid)
  /-- The witness's MPC block lacks the contract; `m` is its DBC proof's method. -/
  | witnessMissesContract (t : Txid) (b : BundleId) (c : ContractId) (m : DbcMethod)
  | bundleAbsent (b : BundleId)
  | opBundleAbsent (o : OpId)
  | outpointUnknown (o : Outpoint) (c : ContractId)
  /-- A bundle is filed under another contract (`DistinctBundleContract`). -/
  | distinctBundleContract (b : BundleId) (present expected : ContractId)
  /-- An operation is filed under another bundle (`DistinctBundleOp`). -/
  | distinctBundleOp (o : OpId) (present expected : BundleId)
  | bundleWitnessUnknown (b : BundleId)
  | bundleContractUnknown (b : BundleId)
  deriving DecidableEq, Repr

/-- Why two copies of a seal witness do not merge (`SealWitnessMergeError`). -/
inductive SealWitnessMergeError where
  | mpcMismatch (e : Mpc.MergeError)
  | dbcMismatch
  deriving DecidableEq, Repr

/-- Stash errors (`StockError`, with the input errors of composition and fascia). -/
inductive StockError where
  | schemaNotImported (s : SchemaId)
  /-- A schema definition does not verify (`DataError::SchemaDef`). -/
  | schemaDef (s : SchemaId) (e : SchemaRules.SchemaDefError)
  | inconsistency (i : Inconsistency)
  /-- The best witness of a needed bundle is archived; a consignment whose bundle
  has no valid witness is stale. -/
  | absentValidWitness
  | witnessUnresolved (t : Txid) (e : WitnessResolverError)
  | bundlesInconsistency
  /-- A requested transition is concealed in its stored bundle (`ConsignError::Concealed`). -/
  | concealed (b : BundleId) (o : OpId)
  | unrelatedTransition (o : OpId)
  /-- A fascia has no bundle for the contract (`ConsignError::UnrelatedContract`). -/
  | unrelatedContract (c : ContractId)
  | noRequestedTransition (b : BundleId)
  /-- A transition a fascia bundle's requested ones spend from is one of its known transitions
  placed after its child (`ConsignError::ConcealedTransition`). -/
  | concealedTransition (b : BundleId) (o : OpId)
  /-- A transition a fascia bundle's requested ones spend from is in its input map and not
  known (`ConsignError::UnorderedTransition`). -/
  | unorderedTransition (b : BundleId) (o : OpId)
  /-- A fascia bundle knows a transition its input map does not reference. -/
  | invalidBundle (c : ContractId) (b : BundleId)
  /-- An incoming copy of an operation does not merge with the stored one (`DataError`). -/
  | mergeReveal (e : MergeRevealError)
  /-- A seal witness does not merge with the stored one (`DataError`). -/
  | witnessMerge (e : SealWitnessMergeError)
  /-- An anchor's MPC proof puts its contract elsewhere (`DataError`). -/
  | invalidMpcProof (e : Mpc.InvalidProof)
  /-- More bundles than a consignment holds (`ConsignError::TooManyBundles`). -/
  | tooManyBundles
  deriving DecidableEq, Repr

/-- `Inconsistency`'s Display text. -/
def Inconsistency.message : Inconsistency → String
  | .contractAbsent c =>
    s!"contract {c} is unknown. Probably you haven't imported the contract yet."
  | .schemaAbsent s => s!"schema {s} is unknown."
  | .witnessAbsent t => s!"information about witness {t} is absent."
  | .witnessMissesContract t b c m =>
    s!"witness {t} for the bundle {b} misses contract {c} information in {m} anchor."
  | .bundleAbsent b => s!"bundle {b} is absent."
  | .opBundleAbsent o => s!"bundle matching state transition {o} is absent in the store."
  | .outpointUnknown o c => s!"outpoint {o} is not part of the contract {c}."
  | .distinctBundleContract b p e => s!"store already contains information about bundle {b} " ++
    s!"which specifies contract {p} instead of contract {e}."
  | .distinctBundleOp o p e => s!"store already contains information about operation {o} " ++
    s!"which specifies bundle {p} instead of bundle {e}."
  | .bundleWitnessUnknown b => s!"absent information about witness for bundle {b}."
  | .bundleContractUnknown b => s!"contract id for bundle {b} is not known."

/-- `SchemaDefError`'s Display text; a missing type's id and a schema failure in the model's
`Repr`, as the model has no text for them. -/
def SchemaRules.SchemaDefError.message : SchemaRules.SchemaDefError → String
  | .typeLibIdMismatch k a => s!"type library is keyed by {k}, but its content commits to {a}."
  | .scriptIdMismatch k a => s!"AluVM library is keyed by {k}, but its content commits to {a}."
  | .scriptAbsent l => s!"the AluVM library {l}, required by the schema, is missing."
  | .scriptExtraneous l => s!"the AluVM library {l} is not reachable from the schema."
  | .typeLibExtraneous l => s!"the type library {l} is not needed by the schema."
  | .incompleteTypeLibs m => s!"the type libraries do not form a complete type system. {m}"
  | .typeAbsent t => "the type libraries do not define a type the schema commits to. " ++
    s!"type with id `{reprStr t}` is not a part of the type system."
  | .schema f => reprStr f

/-- The Display text of an MPC proof at another position (`InvalidProof`); the protocol id as
its bytes. -/
def Mpc.InvalidProof.message (e : Mpc.InvalidProof) : String :=
  s!"the provided merkle proof protocol id {e.protocolId.d} position {e.actual} doesn't " ++
    s!"match the expected position {e.expected} within the tree of width {e.width}."

/-- The Display text of MPC blocks that do not merge (`mpc::MergeError`). -/
def Mpc.MergeError.message : Mpc.MergeError → String
  | .invalidProof e => e.message
  | .unrelatedBlocks b m => "attempt to merge two unrelated LNPBP-4 blocks with different " ++
    s!"Merkle roots (base {b}, merged-in {m})."

/-- `StockError`'s Display text, amplify's `#[display(inner)]`: what a variant wraps, the name
of a unit variant, the first field of `WitnessUnresolved` (its txid); an inconsistency with its
note on a separate line. -/
def StockError.message : StockError → String
  | .schemaNotImported s => toString s
  | .schemaDef s e => s!"the schema definition of {s} does not verify. {e.message}"
  | .inconsistency i => i.message ++ "\nIt may happen due to an RGB ops library bug, or " ++
    "indicate internal inconsistency and compromised data storage."
  | .absentValidWitness => "AbsentValidWitness"
  | .witnessUnresolved t _ => toString t
  | .bundlesInconsistency => "BundlesInconsistency"
  | .concealed b o => s!"the spent state from transition {o} inside bundle {b} is concealed."
  | .unrelatedTransition o => s!"state transition {o} is not a part of the bundle."
  | .unrelatedContract _ => "the requested contract is unrelated to other inputs."
  | .noRequestedTransition b =>
    s!"none of the transitions of bundle {b} is requested by the consignment."
  | .concealedTransition b o => s!"the transition {o} inside bundle {b} is concealed."
  | .unorderedTransition b o => s!"the transition {o} inside bundle {b} appears after its child."
  | .invalidBundle c b => s!"bundle {b} for contract {c} contains invalid transition input map."
  | .mergeReveal e => e.message
  | .witnessMerge (.mpcMismatch e) => e.message
  | .witnessMerge .dbcMismatch =>
    "seal witnesses can't be merged since they have different DBC proofs."
  | .invalidMpcProof e => e.message
  | .tooManyBundles =>
    "unable to construct consignment: history size too large, resulting in too many transitions."

/-- Where a composition retrieves the SPV proofs the stash lacks (`ResolveSpvProof`). -/
abbrev SpvResolver := Txid → Except WitnessResolverError SpvProof

/-- The SPV proofs a composition retrieved, in txid order (`RetrievedSpvProofs`). -/
abbrev RetrievedSpvProofs := List (Txid × SpvProof)

/-- The SPV proof of a transaction mined on the simulated chain (an indexer's
`resolve_spv_proof`). -/
def Chain.spvResolver (c : Chain) : SpvResolver := fun t =>
  match c.spvProof? t with
  | some p => .ok p
  | none => .error (.resolverIssue (some t) "transaction not mined")

structure Stock where
  schemas : List SchemaRules := []
  geneses : List Genesis := []
  bundles : List (BundleId × TransitionBundle) := []
  witnesses : List SealWitness := []
  ords : List (Txid × WitnessOrd) := []
  secretSeals : List (SecretSeal × GraphSeal) := []
  invalidOps : List OpId := []
  opBundle : List (OpId × BundleId) := []
  bundleContract : List (BundleId × ContractId) := []
  bundleWitnesses : List (BundleId × Txid) := []
  /-- Spend edges: spent opout, spending operation, its bundle. -/
  opInputs : List (Opout × OpId × BundleId) := []
  outpointOpouts : List (ContractId × Outpoint × Opout) := []
  secretOpouts : List (ContractId × SecretSeal × Opout) := []
  allocs : List AllocRow := []
  globals : List GlobalRow := []
  /-- The type libraries each imported schema definition brought. -/
  typeLibs : List (SchemaId × List TypeLib) := []
  deriving Repr, Inhabited

namespace Stock

/-! ## Lookups -/

def rules? (s : Stock) (id : SchemaId) : Option SchemaRules := s.schemas.find? (·.schema.schemaId == id)
def genesis? (s : Stock) (cid : ContractId) : Option Genesis := s.geneses.find? (·.contractId == cid)
def bundle? (s : Stock) (b : BundleId) : Option TransitionBundle := (s.bundles.find? (·.1 == b)).map (·.2)
def witness? (s : Stock) (t : Txid) : Option SealWitness := s.witnesses.find? (·.tx.txid == t)
def ord? (s : Stock) (t : Txid) : Option WitnessOrd := (s.ords.find? (·.1 == t)).map (·.2)
def bundleOf? (s : Stock) (o : OpId) : Option BundleId := (s.opBundle.find? (·.1 == o)).map (·.2)
def witnessIdsOf (s : Stock) (b : BundleId) : List Txid :=
  (s.bundleWitnesses.filter (·.1 == b)).map (·.2) |>.eraseDups
/-- Bundles a witness anchors, in `BundleId` order (`bundles_of_witness`). -/
def bundlesOfWitness (s : Stock) (t : Txid) : List BundleId :=
  ((s.bundleWitnesses.filter (·.2 == t)).map (·.1)).eraseDups.mergeSort
    fun x y => compare x y != .gt
/-- Operations of a bundle, in `OpId` order (`ops_in_bundle`). -/
def opsInBundle (s : Stock) (b : BundleId) : List OpId :=
  ((s.opBundle.filter (·.2 == b)).map (·.1)).mergeSort fun x y => compare x y != .gt
/-- Operations spending an output of `o`, in `OpId` order (`op_children`). -/
def childOps (s : Stock) (o : OpId) : List OpId :=
  ((s.opInputs.filter fun (i, _, _) => i.op == o).map (·.2.1)).eraseDups.mergeSort
    fun x y => compare x y != .gt
/-- Opouts an operation spends, in `Opout` order (`input_opouts_for_op`). -/
def inputsOf (s : Stock) (o : OpId) : List Opout :=
  ((s.opInputs.filter fun (_, child, _) => child == o).map (·.1)).mergeSort
    fun x y => compare x y != .gt

/-- The bundle has a stored witness that is not archived. -/
def bundleHasValidWitness (s : Stock) (b : BundleId) : Bool :=
  (s.witnessIdsOf b).any fun t => (s.ord? t).any WitnessOrd.isValid

/-- Best witness of a set (`select_valid_witness`): every id needs a stored
status; the least status wins (ties: smallest txid); archived is refused. -/
def selectValidWitness (s : Stock) (ids : List Txid) : Except StockError (Txid × WitnessOrd) := do
  let mut best : Option (Txid × WitnessOrd) := none
  for t in ids.mergeSort (fun a b => compare a b != .gt) do
    match s.ord? t with
    | none => throw (.inconsistency (.witnessAbsent t))
    | some o => match best with
      | none => best := some (t, o)
      | some (_, bo) => if compare o bo == .lt then best := some (t, o)
  match best with
  | none => throw (.inconsistency (.witnessAbsent default))
  | some (t, o) => if o.isValid then return (t, o) else throw .absentValidWitness

/-! ## Storing -/

/-- Import a schema with its scripts (`import_schema_definition`); importing twice changes nothing. -/
def importSchema (s : Stock) (r : SchemaRules) : Stock :=
  if (s.rules? r.schema.schemaId).isSome then s else { s with schemas := s.schemas ++ [r] }

/-- Remember a seal the wallet will receive on, so its concealed form can be revealed. -/
def storeSecretSeal (s : Stock) (g : GraphSeal) : Stock :=
  if s.secretSeals.any (·.1 == g.conceal) then s
  else { s with secretSeals := s.secretSeals ++ [(g.conceal, g)] }

private def putWitnessOrd (s : Stock) (t : Txid) (o : WitnessOrd) : Stock :=
  { s with ords := (s.ords.filter (·.1 != t)) ++ [(t, o)] }

/-- Set the status of a witness, stored or not (`upsert_witness`); validity is not derived again. -/
def upsertWitness (s : Stock) (t : Txid) (o : WitnessOrd) : Stock := putWitnessOrd s t o

/-- Index and store an operation's assignments: revealed seals give rows and
outpoint entries (a witness-output seal under `witness`), concealed ones give
secret-seal entries. -/
private def addAssignments (s : Stock) (cid : ContractId) (op : Operation) (witness : Option Txid)
    (bundle : Option BundleId) : Stock :=
  op.assignments.toList.foldl (fun s (ty, ta) =>
    ta.items.zipIdx.foldl (fun s ((bs, st), no) =>
      let opout : Opout := ⟨op.id, ty, no.toUInt16⟩
      match bs.revealed? with
      | some g =>
        let row : AllocRow := ⟨cid, opout, g.outpoint?.map (·.txid), g.vout, bundle, .ofRevealed st⟩
        let idx := match g.outpoint?, witness with
          | some o, _ => some o
          | none, some w => some ⟨w, g.vout⟩
          | none, none => none
        { s with allocs := if s.allocs.contains row then s.allocs else s.allocs ++ [row]
                 outpointOpouts := match idx with
                   | some o => if s.outpointOpouts.contains (cid, o, opout) then s.outpointOpouts
                     else s.outpointOpouts ++ [(cid, o, opout)]
                   | none => s.outpointOpouts }
      | none =>
        { s with secretOpouts := s.secretOpouts ++ [(cid, bs.toSecret, opout)] }) s) s

private def addGlobals (s : Stock) (cid : ContractId) (op : Operation) (bundle : Option BundleId) : Stock :=
  let rows := (op.globalEntries none).map fun (ty, e) => GlobalRow.mk cid ty e.ord e.value bundle
  { s with globals := s.globals ++ rows.filter (fun r => !s.globals.contains r) }

/-- Store genesis, merged into a stored copy (`consume_genesis`): a seal revealed in either copy
stays revealed; state and indexes come from the incoming copy. -/
def consumeGenesis (s : Stock) (g : Genesis) : Except StockError Stock := do
  let cid := g.contractId
  let s ← match s.genesis? cid with
    | none => pure { s with geneses := s.geneses ++ [g] }
    | some old =>
      let merged ← (old.mergeReveal g).mapError .mergeReveal
      pure { s with geneses := s.geneses.map fun x => if x.contractId == cid then merged else x }
  let s := addGlobals s cid (.genesis g) none
  return addAssignments s cid (.genesis g) none none

/-- Index a bundle under a witness and derive the state of its known transitions (`index_bundle`,
`add_transition`): a bundle filed under another contract, or an operation filed under another
bundle, is refused, and so is an assignment of a contract without genesis. -/
def indexBundle (s : Stock) (cid : ContractId) (b : TransitionBundle) (witness : Txid) :
    Except StockError Stock := do
  let bid := b.bundleId
  if let some c := (s.bundleContract.find? (·.1 == bid)).map (·.2) then
    if c != cid then throw (.inconsistency (.distinctBundleContract bid c cid))
  let contracts := if s.bundleContract.any (·.1 == bid) then s.bundleContract
    else s.bundleContract ++ [(bid, cid)]
  let witnesses := if s.bundleWitnesses.contains (bid, witness) then s.bundleWitnesses
    else s.bundleWitnesses ++ [(bid, witness)]
  let mut s := { s with bundleContract := contracts, bundleWitnesses := witnesses }
  for kt in b.knownTransitions do
    let t := kt.transition
    if let some present := s.bundleOf? kt.opid then
      if present != bid then throw (.inconsistency (.distinctBundleOp kt.opid present bid))
    if !t.assignments.isEmpty && (s.genesis? cid).isNone then
      throw (.inconsistency (.contractAbsent cid))
    let inputs := (t.inputs.toList.map (·, kt.opid, bid)).filter (!s.opInputs.contains ·)
    let opBundle := if s.opBundle.any (·.1 == kt.opid) then s.opBundle
      else s.opBundle ++ [(kt.opid, bid)]
    s := { s with opBundle, opInputs := s.opInputs ++ inputs }
    s := addGlobals s cid (.transition t) (some bid)
    s := addAssignments s cid (.transition t) (some witness) (some bid)
  return s

/-- Store a bundle, merged into a stored copy (`consume_bundle`): a transition both know is
merge-revealed, one only the incoming copy knows goes last. -/
def consumeBundle (s : Stock) (b : TransitionBundle) : Except StockError Stock := do
  let bid := b.bundleId
  match s.bundle? bid with
  | none => return { s with bundles := s.bundles ++ [(bid, b)] }
  | some old =>
    let merged ← (old.mergeReveal b).mapError .mergeReveal
    return { s with bundles := s.bundles.map fun (i, x) => (i, if i == bid then merged else x) }

/-- Store a seal witness, merging it into a stored copy (`consume_witness`): the DBC proofs
must be equal and the MPC blocks of one commitment, whose revealed leaves are joined; each input
keeps the copy with a witness, the stored one on a tie; a stored SPV proof is kept, an incoming
one is taken only when none is stored. -/
def consumeWitness (s : Stock) (w : SealWitness) : Except StockError Stock := do
  match s.witness? w.tx.txid with
  | none => return { s with witnesses := s.witnesses ++ [w] }
  | some old =>
    if old.dbcProof != w.dbcProof then throw (.witnessMerge .dbcMismatch)
    let mpcBlock ← (old.mpcBlock.merge w.mpcBlock).mapError (.witnessMerge ∘ .mpcMismatch)
    let merged :=
      { old with tx := old.tx.mergeReveal w.tx, mpcBlock, spvProof := old.spvProof <|> w.spvProof }
    let witnesses := s.witnesses.map fun x => if x.tx.txid == w.tx.txid then merged else x
    return { s with witnesses }

/-- Replace the SPV proof of a stored witness. -/
def setSpvProof (s : Stock) (t : Txid) (p : Option SpvProof) : Stock :=
  let set (w : SealWitness) : SealWitness := if w.tx.txid == t then { w with spvProof := p } else w
  { s with witnesses := s.witnesses.map set }

/-- Store one SPV proof (`store_spv_proof`); whether anything changed: false for an unknown
witness or an equal stored proof. -/
def storeSpvProof (s : Stock) (t : Txid) (p : SpvProof) : Stock × Bool :=
  (s.setSpvProof t (some p), (s.witness? t).any (·.spvProof != some p))

/-! ## (In)validation -/

/-- Mark operations and every operation built on them invalid (`set_ops_as_invalid`), depth
first. The operations `visited` by one update are walked once; one already invalid is walked
again, as it may have gained descendants. Returns the stash and the visited operations. -/
def setOpsInvalid (s : Stock) (ops : List OpId) (visited : List OpId := []) :
    Stock × List OpId :=
  -- each step pops one operation, and pushes its children when it was not visited
  let rec go (fuel : Nat) (s : Stock) (visited todo : List OpId) : Stock × List OpId :=
    match fuel, todo with
    | 0, _ | _, [] => (s, visited)
    | fuel + 1, o :: rest =>
      if visited.contains o then go fuel s visited rest
      else
        let invalidOps := if s.invalidOps.contains o then s.invalidOps else s.invalidOps ++ [o]
        go fuel { s with invalidOps } (visited ++ [o]) (s.childOps o ++ rest)
  go (ops.length + s.opInputs.length + 1) s visited ops

/-- Decide whether `o` is valid again (`maybe_update_ops_as_valid`): its bundle needs a valid
witness and no input may be invalid, an uncertain parent being decided first; a valid `o` leaves
the invalid operations and its invalid or uncertain children are decided next. Returns the stash,
the operations still uncertain and the verdict. -/
def validFrom (fuel : Nat) (s : Stock) (uncertain : List OpId) (o : OpId) :
    Stock × List OpId × Bool :=
  match fuel with
  | 0 => (s, uncertain, false)
  | fuel + 1 =>
    -- inputs in `Opout` order, up to the first invalid one
    let parent (acc : Stock × List OpId × Bool) (i : Opout) : Stock × List OpId × Bool :=
      if !acc.2.2 then acc
      else if acc.2.1.contains i.op then validFrom fuel acc.1 acc.2.1 i.op
      else (acc.1, acc.2.1, !acc.1.invalidOps.contains i.op)
    let child (acc : Stock × List OpId) (c : OpId) : Stock × List OpId :=
      if acc.1.invalidOps.contains c || acc.2.contains c then
        let (s, uncertain, _) := validFrom fuel acc.1 acc.2 c
        (s, uncertain)
      else acc
    let witnessed := (s.bundleOf? o).any s.bundleHasValidWitness
    let (s, uncertain, valid) := (s.inputsOf o).foldl parent (s, uncertain, witnessed)
    let uncertain := uncertain.filter (· != o)
    if !valid then (s, uncertain, false)
    else
      let s := { s with invalidOps := s.invalidOps.filter (· != o) }
      let (s, uncertain) := (s.childOps o).foldl child (s, uncertain)
      (s, uncertain, true)

/-- Revalidate from `seeds` in order, each uncertain until decided; an operation the walk does
not reach keeps its status. -/
def revalidate (s : Stock) (seeds : List OpId) : Stock :=
  -- the fuel bounds the depth of the walk
  let fuel := (s.opBundle.length + 1) * (s.opInputs.length + 1)
  let step (acc : Stock × List OpId) (o : OpId) : Stock × List OpId :=
    let (s, uncertain, _) := validFrom fuel acc.1 acc.2 o
    (s, uncertain)
  (seeds.foldl step (s, seeds.eraseDups)).1

/-! ## Accepting consignments -/

/-- What an SPV proof says against the resolver's chain (`SpvCheck`). -/
inductive SpvCheck where
  | absent
  /-- The resolver gives no block headers. -/
  | uncheckable
  /-- The proof does not verify against the header at its height. -/
  | refuted
  | confirmed (pos : WitnessPos)
  deriving DecidableEq, Repr

/-- Check an SPV proof against the header at its height (`resolve_witness_spv`): a header error
other than `notSupported` fails, and so does a block time before the layer 1's first block. -/
def checkSpv (r : Resolver) (l : Layer1) (txid : Txid) :
    Option SpvProof → Except WitnessResolverError SpvCheck
  | none => .ok .absent
  | some p =>
    match r.getBlockHeader p.blockHeight with
    | .error .notSupported => .ok .uncheckable
    | .error e => .error e
    | .ok h =>
      match p.verifiedPos txid h l with
      | .error _ => .ok .refuted
      | .ok none => .error .invalidResolverData
      | .ok (some pos) => .ok (.confirmed pos)

/-- Status of a witness: a confirmed SPV proof gives its mined position, otherwise the
resolver; returned with what the proof check said. -/
def resolveWitnessOrd (r : Resolver) (l : Layer1) (txid : Txid) (spv : Option SpvProof) :
    Except StockError (WitnessOrd × SpvCheck) := do
  let check ← (checkSpv r l txid spv).mapError (.witnessUnresolved txid)
  if let .confirmed pos := check then return (.mined pos, check)
  match r.resolveWitness txid with
  | .error e => throw (.witnessUnresolved txid e)
  | .ok st => return (st.witnessOrd, check)

/-- Accept a validated consignment (`consume_consignment`): re-resolve every
witness; for a bundle whose witness is not valid, resolve the bundle's stored
witnesses in txid order up to the first valid one. A bundle left with no valid
witness (by these answers, or by the stored status of an alternative not asked
about) refuses the consignment (`absentValidWitness`); otherwise store genesis,
the consignment's witnesses with their fresh statuses (an alternative keeps its
stored one), bundles and indexes. When an operation the consignment's bundles
reveal is invalid, revalidate from those operations. The schema must be imported.
An SPV proof no check verified is not stored unless the stash holds that very
proof and the chain did not refute it; a refuted proof the stash holds is dropped. -/
def consumeConsignment (s : Stock) (vc : ValidConsignment) (r : Resolver) : Except StockError Stock := do
  let c := vc.consignment
  let cid := c.contractId
  let l := c.genesis.chainNet.layer1
  let mut resolved : List (Txid × WitnessOrd) := []
  -- proofs no check verified, with whether the chain refuted them
  let mut unverified : List (Txid × SpvProof × Bool) := []
  for w in c.bundles do
    if !(resolved.any (·.1 == w.witnessId)) then
      let (o, check) ← resolveWitnessOrd r l w.witnessId w.spvProof
      resolved := resolved ++ [(w.witnessId, o)]
      if let some p := w.spvProof then
        if check == .refuted || check == .uncheckable then
          unverified := unverified ++ [(w.witnessId, p, check == .refuted)]
  for w in c.bundles do
    if (resolved.lookup w.witnessId).any WitnessOrd.isValid then continue
    for t in (s.witnessIdsOf w.bundle.bundleId).mergeSort fun a b => compare a b != .gt do
      if !(resolved.any (·.1 == t)) then
        match r.resolveWitness t with
        | .error e => throw (.witnessUnresolved t e)
        | .ok st => resolved := resolved ++ [(t, st.witnessOrd)]
      if (resolved.lookup t).any WitnessOrd.isValid then break
  let ordOf (t : Txid) : Option WitnessOrd := resolved.lookup t <|> s.ord? t
  let stale := c.bundles.filter fun w =>
    !((ordOf w.witnessId).any WitnessOrd.isValid) &&
    !((s.witnessIdsOf w.bundle.bundleId).any fun t => (ordOf t).any WitnessOrd.isValid)
  -- rgb-ops stores the fresh statuses and invalidations before refusing; rgb-lib
  -- runs the call in a savepoint that the error rolls back, so the stash is unchanged
  if !stale.isEmpty then throw .absentValidWitness
  if (s.rules? c.schemaId).isNone then throw (.schemaNotImported c.schemaId)
  let mut s := s
  let mut unstorable : List Txid := []
  for (t, p, refuted) in unverified do
    let stored := (s.witness? t).any (·.spvProof == some p)
    if refuted || !stored then unstorable := unstorable ++ [t]
    if refuted && stored then s := s.setSpvProof t none
  let known := (s.secretSeals.map (·.2))
  let c := c.revealSeals known
  s ← s.consumeGenesis c.genesis
  for w in c.bundles do
    s := putWitnessOrd s w.witnessId ((ordOf w.witnessId).getD .archived)
    s ← s.indexBundle cid w.bundle w.witnessId
    let block ← (Mpc.MerkleBlock.ofProof w.anchor.mpcProof cid w.bundle.bundleId).mapError
      .invalidMpcProof
    let spv := if unstorable.contains w.witnessId then none else w.spvProof
    s ← s.consumeWitness ⟨w.tx, block, w.anchor.dbcProof, spv⟩
    s ← s.consumeBundle w.bundle
  let touched := c.bundles.flatMap fun w => w.bundle.knownOpids.toList
  return if touched.any s.invalidOps.contains then s.revalidate touched else s

/-- Consume a fascia (`consume_fascia`): store the witness with the given status
and every bundle; no validation happens here. -/
def consumeFascia (s : Stock) (f : Fascia) (o : WitnessOrd) : Except StockError Stock := do
  let t := f.witnessId
  let mut s ← s.consumeWitness f.sealWitness
  s := putWitnessOrd s t o
  for (cid, b) in f.bundles.toList do
    if b.checkOpidCommitments.toOption.isNone then throw (.invalidBundle cid b.bundleId)
    s ← s.indexBundle cid b t
    if (s.genesis? cid).isNone then throw (.inconsistency (.contractAbsent cid))
    s ← s.consumeBundle b
  return s

/-! ## State -/

/-- A stored allocation is visible: genesis state, or its operation is valid and
its bundle has a valid witness. -/
def rowVisible (s : Stock) (r : AllocRow) : Bool :=
  !s.invalidOps.contains r.opout.op &&
    match r.bundleId with
    | none => true
    | some b => s.bundleHasValidWitness b

/-- Visible allocations with their outpoint: a witness-output seal appears once
per valid witness of its bundle. -/
def allocations (s : Stock) (cid : ContractId) : List (Outpoint × Opout × AllocatedState) :=
  (s.allocs.filter fun r => r.contractId == cid && s.rowVisible r).flatMap fun r =>
    match r.sealTxid, r.bundleId with
    | some t, _ => [(⟨t, r.vout⟩, r.opout, r.state)]
    | none, some b =>
      ((s.witnessIdsOf b).filter fun t => (s.ord? t).any WitnessOrd.isValid).map fun t =>
        (⟨t, r.vout⟩, r.opout, r.state)
    | none, none => []

/-- Visible allocations at given outpoints (`contract_assignments_for`). -/
def allocationsAt (s : Stock) (cid : ContractId) (outpoints : List Outpoint) :
    List (Outpoint × Opout × AllocatedState) :=
  (s.allocations cid).filter fun (o, _, _) => outpoints.contains o

/-- Global values of a type, latest first, cut to the schema limit; values of
bundles without a valid witness are dropped. -/
def globalValues (s : Stock) (cid : ContractId) (ty : GlobalStateType) : List RevealedData :=
  let limit := ((s.genesis? cid).bind fun g => (s.rules? g.schemaId).bind fun r =>
    (r.schema.globalTypes.find? ty).map (·.globalStateSchema.maxItems)).getD 0
  let rows := s.globals.filter fun r => r.contractId == cid && r.ty == ty &&
    match r.bundleId with
    | none => true
    | some b => s.bundleHasValidWitness b
  let sorted := rows.mergeSort fun a b => compare a.ord b.ord != .gt
  (sorted.reverse.take limit).map (·.value)

/-- Contracts with any index entry at the outpoints (no validity filter). -/
def contractsAssigning (s : Stock) (outpoints : List Outpoint) : List ContractId :=
  ((s.outpointOpouts.filter fun (_, o, _) => outpoints.contains o).map (·.1)).eraseDups

/-! ## Unsafe history -/

/-- Witnesses above a safe height, by contract and height (0: not mined). -/
abbrev UnsafeHistory := OrdMap ContractId (OrdMap Nat (OrdSet Txid))

/-- Weigh a bundle and, depth first, the bundles it spends from (`_check_bundle_history`): each
bundle once per call; its best witness counts when mined above `safeHeight` or not mined;
genesis ends the walk. -/
def checkBundleHistory (s : Stock) (safeHeight : Nat) :
    Nat → BundleId → UnsafeHistory × List BundleId →
    Except StockError (UnsafeHistory × List BundleId)
  | 0, _, acc => .ok acc
  | fuel + 1, b, (hist, visited) => do
    if visited.contains b then return (hist, visited)
    let ids := s.witnessIdsOf b
    if ids.isEmpty then throw (.inconsistency (.bundleWitnessUnknown b))
    let some cid := (s.bundleContract.find? (·.1 == b)).map (·.2)
      | throw (.inconsistency (.bundleContractUnknown b))
    let (w, ord) ← s.selectValidWitness ids
    let height? := match ord with
      | .mined p => if p.height > safeHeight then some p.height else none
      | _ => some 0
    let add (h : Nat) := hist.alter cid fun m => (m.getD {}).alter h fun ts => (ts.getD {}).insert w
    let mut acc := ((height?.map add).getD hist, visited ++ [b])
    for o in s.opsInBundle b do
      for i in s.inputsOf o do
        if let some ib := s.bundleOf? i.op then acc ← checkBundleHistory s safeHeight fuel ib acc
    return acc

/-- The witnesses above `safeHeight` the visible state at an outpoint depends on, per contract
(`get_outpoint_unsafe_history`); genesis state there is refused (`OpBundleAbsent`). -/
def outpointUnsafeHistory (s : Stock) (o : Outpoint) (safeHeight : Nat) :
    Except StockError UnsafeHistory := do
  let cids := (s.contractsAssigning [o]).mergeSort fun a b => compare a b != .gt
  let mut acc : UnsafeHistory × List BundleId := ({}, [])
  for cid in cids do
    for (_, opout, _) in s.allocationsAt cid [o] do
      let some b := s.bundleOf? opout.op | throw (.inconsistency (.opBundleAbsent opout.op))
      acc ← s.checkBundleHistory safeHeight (s.bundles.length + 1) b acc
  return acc.1

/-! ## Schemata -/

/-- An imported schema by id and name (`SchemaInfo`). -/
structure SchemaInfo where
  id : SchemaId
  name : String
  deriving DecidableEq, Repr

/-- Every imported schema, in schema id order (`schemata`). -/
def schemata (s : Stock) : List SchemaInfo :=
  (s.schemas.map fun r => ⟨r.schema.schemaId, r.schema.name⟩).mergeSort
    fun a b => compare a.id b.id != .gt

/-! ## Witness updates -/

/-- Re-resolve stored witnesses (`update_witnesses`): mined at or above
`afterHeight`, tentative and archived ones (ignored ones are skipped) and the stored ones in
`force`, each by its stored SPV proof first, then by the resolver; a refuted proof is dropped. A
witness that becomes archived invalidates the operations of its bundles left without a valid
witness; one that becomes valid revalidates from the operations of its bundles.
Returns the stash, how many witnesses resolved, and those whose resolution failed with the error,
which keep their status. -/
def updateWitnessesWith (s : Stock) (r : Resolver) (afterHeight : Nat := 1)
    (force : List Txid := []) : Stock × Nat × List (Txid × StockError) :=
  let l := (s.geneses.head?.map (·.chainNet.layer1)).getD .bitcoin
  let candidates := s.ords.filter fun (t, o) => force.contains t || match o with
    | .mined p => p.height ≥ max afterHeight 1
    | .tentative | .archived => true
    | .ignored => false
  -- every status first, with the witnesses that became archived and those that became valid
  let step (acc : Stock × List (Txid × StockError) × List Txid × List Txid)
      (e : Txid × WitnessOrd) :=
    let (s, failed, archived, restored) := acc
    let (t, old) := e
    match resolveWitnessOrd r l t ((s.witness? t).bind (·.spvProof)) with
    | .error e => (s, failed ++ [(t, e)], archived, restored)
    | .ok (o, check) =>
      let s := if check == .refuted then s.setSpvProof t none else s
      let archived := if old.isValid && !o.isValid then archived ++ [t] else archived
      let restored := if !old.isValid && o.isValid then restored ++ [t] else restored
      (putWitnessOrd s t o, failed, archived, restored)
  let (s, failed, archived, restored) := candidates.foldl step (s, [], [], [])
  -- then the operations of their bundles left without a valid witness, in one walk
  let bundles := (archived.flatMap s.bundlesOfWitness).filter (!s.bundleHasValidWitness ·)
  let s := (s.setOpsInvalid (bundles.flatMap s.opsInBundle)).1
  -- then from the operations of the bundles of each witness that became valid, in txid order
  let restored := restored.mergeSort fun a b => compare a b != .gt
  let seeds := restored.flatMap fun t => (s.bundlesOfWitness t).flatMap s.opsInBundle
  (s.revalidate seeds, candidates.length - failed.length, failed)

/-- `updateWitnessesWith`: the stash and the witnesses whose resolution failed. -/
def updateWitnesses (s : Stock) (r : Resolver) (afterHeight : Nat := 1) (force : List Txid := []) :
    Stock × List Txid :=
  let (s, _, failed) := s.updateWitnessesWith r afterHeight force
  (s, failed.map (·.1))

/-! ## Composing consignments -/

/-- Height used to order bundles: mined height, tentative and ignored last. -/
def ordHeight : WitnessOrd → Nat
  | .mined p => p.height
  | .tentative => Bound.u32 - 1
  | .ignored => Bound.u32
  | .archived => Bound.u32

/-- The witness bundle of a stored bundle revealing only `opid` (`witness_bundle` with
`to_concealed_except`), anchored by witness `w`. -/
def witnessBundle (s : Stock) (cid : ContractId) (bid : BundleId) (opid : OpId) (w : Txid) :
    Except StockError WitnessBundle := do
  let some b := s.bundle? bid | throw (.inconsistency (.bundleAbsent bid))
  let wb ← (b.concealedExcept opid).mapError fun _ => StockError.unrelatedTransition opid
  let some sw := s.witness? w | throw (.inconsistency (.witnessAbsent w))
  let some a := sw.anchor? cid
    | throw (.inconsistency (.witnessMissesContract w bid cid sw.dbcProof.method))
  return { tx := sw.tx, spvProof := sw.spvProof, anchor := a, bundle := wb }

/-- Bundles being composed with their heights, and mined witnesses lacking a stored SPV proof. -/
structure Composition where
  bundles : List (BundleId × WitnessBundle × Nat) := []
  pendingSpv : List Txid := []
  deriving Inhabited

/-- Compose an operation's transition (`consign_operations`, `consign_bundles`): the first
operation of a bundle selects the bundle's best valid witness, a later one is revealed in it.
With a `named` witness the bundle does not have, the operation is skipped (none); a bundle that
has it is anchored by it alone. Returns the transition's inputs. -/
def compose (s : Stock) (cid : ContractId) (acc : Composition) (o : OpId)
    (named : Option Txid := none) : Except StockError (Option (Composition × List OpId)) := do
  let some bid := s.bundleOf? o | throw (.inconsistency (.opBundleAbsent o))
  let some b := s.bundle? bid | throw (.inconsistency (.bundleAbsent bid))
  let some t := b.transition? o | throw (.concealed bid o)
  let inputs := t.inputs.toList.map (·.op)
  let ids := s.witnessIdsOf bid
  if ids.isEmpty then throw (.inconsistency (.bundleWitnessUnknown bid))
  if named.any (!ids.contains ·) then return none
  match acc.bundles.find? (·.1 == bid) with
  | some (_, wb, _) =>
    let (rb, _) ← (wb.bundle.revealTransition t).mapError fun _ => .unrelatedTransition o
    let reveal (e : BundleId × WitnessBundle × Nat) : BundleId × WitnessBundle × Nat :=
      if e.1 == bid then (bid, { e.2.1 with bundle := rb }, e.2.2) else e
    return some ({ acc with bundles := acc.bundles.map reveal }, inputs)
  | none =>
    let (w, ord) ← s.selectValidWitness (named.map ([·]) |>.getD ids)
    let wb ← s.witnessBundle cid bid o w
    let pending := wb.spvProof.isNone && (ord matches .mined _)
    let pendingSpv := if pending then acc.pendingSpv ++ [w] else acc.pendingSpv
    return some ({ bundles := acc.bundles ++ [(bid, wb, ordHeight ord)], pendingSpv }, inputs)

/-- The stack's top operation that is neither genesis nor `seen`, and the stack below it. -/
def popUnseen (gid : OpId) (seen : List OpId) : List OpId → Option (OpId × List OpId)
  | [] => none
  | o :: rest => if o == gid || seen.contains o then popUnseen gid seen rest else some (o, rest)

/-- Compose the `start` operations in order, under the `named` witness when there is one, then
their ancestors under their best witnesses (`consign_operations`, `consign_bundles`): inputs go
on a stack (top first), and each operation the stack holds is composed once. -/
def composeAll (s : Stock) (cid : ContractId) (init : Composition) (start stack : List OpId)
    (named : Option Txid := none) : Except StockError Composition := do
  let gid : OpId := ⟨cid.d⟩
  let mut acc := init
  let mut stack := stack
  for o in start do
    if o == gid then continue
    if let some (acc', inputs) ← s.compose cid acc o named then
      acc := acc'
      stack := inputs.reverse ++ stack
  -- each step composes a stored operation not seen yet, or fails
  let mut seen : List OpId := []
  for _ in [0:s.opBundle.length + 1] do
    match popUnseen gid seen stack with
    | none => break
    | some (o, rest) =>
      seen := seen ++ [o]
      if let some (acc', inputs) ← s.compose cid acc o then
        acc := acc'
        stack := inputs.reverse ++ rest
  return acc

/-- Order composed bundles (`order_bundles`): by height, then bundle id; each goes after the
composed bundles it spends from, the first ready one in that order going next. -/
def orderBundles (s : Stock) (wbs : List (BundleId × WitnessBundle × Nat)) :
    Except StockError (List WitnessBundle) := do
  let sorted := wbs.mergeSort fun a b =>
    a.2.2 < b.2.2 || (a.2.2 == b.2.2 && compare a.1 b.1 != .gt)
  let ids := sorted.map (·.1)
  -- the bundle of an operation: a composed bundle knowing it, or the stored one
  let bundleOf (o : OpId) : Option BundleId :=
    ((sorted.find? (·.2.1.bundle.knows o)).map (·.1)) <|> s.bundleOf? o
  let deps (bid : BundleId) (wb : WitnessBundle) : List BundleId :=
    (wb.bundle.knownTransitions.flatMap fun kt =>
      kt.transition.inputs.toList.filterMap (bundleOf ·.op))
      |>.filter fun d => d != bid && ids.contains d
  let mut placed : List BundleId := []
  let mut out : List WitnessBundle := []
  let mut rest := sorted
  for _ in sorted do
    match rest.find? fun (bid, wb, _) => (deps bid wb).all placed.contains with
    | none => throw .bundlesInconsistency
    | some (bid, wb, _) =>
      placed := placed ++ [bid]
      out := out ++ [wb]
      rest := rest.filter (·.1 != bid)
  return out

/-- Attach the SPV proofs of pending witnesses (`attach_spv_proofs`), best effort: a proof the
resolver does not give is left out; a bundle carrying a proof keeps it. Returns the proofs. -/
def attachSpvProofs (c : Consignment) (pending : List Txid) :
    Option SpvResolver → Consignment × RetrievedSpvProofs
  | none => (c, [])
  | some r =>
    let ids := pending.eraseDups.mergeSort fun a b => compare a b != .gt
    let proofs := ids.filterMap fun t => (r t).toOption.map (t, ·)
    let fill (w : WitnessBundle) : WitnessBundle :=
      if w.spvProof.isNone then { w with spvProof := proofs.lookup w.witnessId } else w
    ({ c with bundles := c.bundles.map fill }, proofs)

/-- Store retrieved SPV proofs (`store_spv_proofs`) and count the witnesses whose proof
changed; an unknown witness is skipped. -/
def storeSpvProofsCounted (s : Stock) (proofs : RetrievedSpvProofs) : Stock × Nat :=
  proofs.foldl (fun (s, n) (t, p) => let (s, ch) := s.storeSpvProof t p; (s, n + ch.toNat)) (s, 0)

def storeSpvProofs (s : Stock) (proofs : RetrievedSpvProofs) : Stock :=
  (s.storeSpvProofsCounted proofs).1

/-- Compose a consignment (`consign`): the operations assigning to `outputs` or
`secrets`, the requested `opids`, and all their ancestors, each in a bundle
anchored by its best valid witness, ordered by height, bundle id and dependency.
With a `witness` named, the requested operations of bundles it does not anchor are left out
and the others are anchored by it. With a resolver, the SPV proofs the stash lacks for mined
witnesses are attached and returned. -/
def consign (s : Stock) (cid : ContractId) (outputs : List Outpoint) (secrets : List SecretSeal)
    (opids : List OpId) (transfer : Bool) (spv : Option SpvResolver := none)
    (witness : Option Txid := none) : Except StockError (Consignment × RetrievedSpvProofs) := do
  let some g := s.genesis? cid | throw (.inconsistency (.contractAbsent cid))
  for o in outputs do
    if !(s.outpointOpouts.any fun (c, op, _) => c == cid && op == o) then
      throw (.inconsistency (.outpointUnknown o cid))
  let fromOutputs := (s.outpointOpouts.filter fun (c, o, _) => c == cid && outputs.contains o).map (·.2.2.op)
  let fromSecrets := (s.secretOpouts.filter fun (c, sec, _) => c == cid && secrets.contains sec).map (·.2.2.op)
  let acc ← s.composeAll cid {} (opids ++ fromOutputs ++ fromSecrets).eraseDups [] witness
  if (s.rules? g.schemaId).isNone then throw (.schemaNotImported g.schemaId)
  let bundles ← s.orderBundles acc.bundles
  if bundles.length > Bound.u32 then throw .tooManyBundles
  let c : Consignment := { transfer, genesis := g, bundles := if transfer then bundles else [] }
  return attachSpvProofs c acc.pendingSpv spv

/-- The DAG of a composed history (`build_ops_dag`): genesis, then each known transition of the
bundles in order, connected once. -/
def buildOpsDag (g : Genesis) (bundles : List WitnessBundle) : List DagNode :=
  (bundles.flatMap (·.bundle.knownTransitions)).foldl connectTransition [⟨g.id, []⟩]

/-- A transfer consignment (`transfer`), under the named witness when there is one. -/
def transfer (s : Stock) (cid : ContractId) (outputs : List Outpoint) (secrets : List SecretSeal)
    (opids : List OpId) (witness : Option Txid) (spv : Option SpvResolver := none) :
    Except StockError (Consignment × RetrievedSpvProofs) :=
  s.consign cid outputs secrets opids true spv witness

/-- A transfer consignment with the DAG of its operations (`transfer_with_dag`). -/
def transferWithDag (s : Stock) (cid : ContractId) (outputs : List Outpoint)
    (secrets : List SecretSeal) (opids : List OpId) (witness : Option Txid)
    (spv : Option SpvResolver := none) :
    Except StockError (Consignment × List DagNode × RetrievedSpvProofs) :=
  (s.transfer cid outputs secrets opids witness spv).map fun (c, p) =>
    (c, buildOpsDag c.genesis c.bundles, p)

/-- The contract consignment of a contract (`export_contract`). -/
def exportContract (s : Stock) (cid : ContractId) : Except StockError Consignment :=
  (s.consign cid [] [] [] false).map (·.1)

/-- A transfer whose last bundle comes from a fascia not consumed yet
(`transfer_from_fascia`): the fascia transitions paying `outputs`/`secrets` (or
listed in `opids`) and those of the bundle they spend from, then their ancestors
from the stash; one they spend from that the bundle's input map holds but the walk
back through its known transitions did not keep is refused. SPV proofs as `consign`. -/
def transferFromFascia (s : Stock) (cid : ContractId) (outputs : List Outpoint)
    (secrets : List SecretSeal) (opids : List OpId) (f : Fascia)
    (spv : Option SpvResolver := none) : Except StockError (Consignment × RetrievedSpvProofs) := do
  let some b := f.bundles.find? cid | throw (.unrelatedContract cid)
  let bid := b.bundleId
  let w := f.witnessId
  let requested (kt : KnownTransition) : Bool :=
    opids.contains kt.opid || kt.transition.assignments.toList.any fun (_, ta) =>
      ta.items.any fun (bs, _) => match bs.revealed? with
        | some g => outputs.contains (g.outpointOr w)
        | none => secrets.contains bs.toSecret
  -- from the last known transition back: the requested ones and those they spend from
  let step (acc : List KnownTransition × List OpId) (kt : KnownTransition) :=
    let (keep, required) := acc
    if required.contains kt.opid || requested kt then
      let parents := kt.transition.inputs.toList.map (·.op)
      (kt :: keep, (required.filter (· != kt.opid) ++ parents).eraseDups)
    else (keep, required)
  let (keep, required) := b.knownTransitions.reverse.foldl step ([], [])
  let required := required.mergeSort fun a b => compare a b != .gt
  if let some o := required.find? b.inputMapOpids.contains then
    match required.find? b.knownOpids.contains with
    | some k => throw (.concealedTransition bid k)
    | none => throw (.unorderedTransition bid o)
  if keep.isEmpty then throw (.noRequestedTransition bid)
  let some a := f.sealWitness.anchor? cid | throw (.unrelatedContract cid)
  let last : WitnessBundle := { tx := f.sealWitness.tx, anchor := a, bundle := { b with knownTransitions := keep } }
  -- the required operations go on the stack largest first
  let init : Composition := { bundles := [(bid, last, Bound.u32)] }
  let acc ← s.composeAll cid init [] required.reverse
  let some g := s.genesis? cid | throw (.inconsistency (.contractAbsent cid))
  if (s.rules? g.schemaId).isNone then throw (.schemaNotImported g.schemaId)
  let bundles ← s.orderBundles acc.bundles
  if bundles.length > Bound.u32 then throw .tooManyBundles
  return attachSpvProofs { transfer := true, genesis := g, bundles } acc.pendingSpv spv

/-- `transferFromFascia` with the DAG of its operations (`transfer_from_fascia_with_dag`). -/
def transferFromFasciaWithDag (s : Stock) (cid : ContractId) (outputs : List Outpoint)
    (secrets : List SecretSeal) (opids : List OpId) (f : Fascia)
    (spv : Option SpvResolver := none) :
    Except StockError (Consignment × List DagNode × RetrievedSpvProofs) :=
  (s.transferFromFascia cid outputs secrets opids f spv).map fun (c, p) =>
    (c, buildOpsDag c.genesis c.bundles, p)

end Stock

end Rgb
