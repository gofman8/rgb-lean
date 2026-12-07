import Rgb.Consensus.Validation

/-!
# Consignments

What one party sends another (`rgb-ops` containers). A consignment holds the
contract genesis and, for a transfer, the witness bundles of every operation in
the history of the transferred state: each bundle with its full witness
transaction, an optional SPV proof and its anchor. It carries no schema, types
or scripts: the receiver validates against the schema rules it imported.

* A **contract** consignment is genesis only (an issuance or an imported contract).
* A **transfer** consignment adds bundles. It is not addressed: the receiver
  finds its state by its concealed seals or outpoints (`assignmentsTo`).
-/

namespace Rgb

/-- Tag of consignment ids. -/
def consignmentTag : String := "urn:lnp-bp:rgb:consignment#2024-03-11"

/-- A bundle with its witness (`WitnessBundle`). Lean equality compares every field;
rgb-ops compares witness ids only (`witnessId`). -/
structure WitnessBundle where
  tx : Tx
  spvProof : Option SpvProof := none
  anchor : Anchor
  bundle : TransitionBundle
  deriving DecidableEq, Repr, Inhabited

def WitnessBundle.witnessId (w : WitnessBundle) : Txid := w.tx.txid

/-! ## Encodings: what a consignment holds, revealed seals and signatures included -/

instance : Encode GraphSeal :=
  ⟨fun s => encFields [encode s.txptr, encode s.vout, encode s.blinding]⟩
instance : Encode GenesisSeal :=
  ⟨fun s => encFields [encode s.txid, encode s.vout, encode s.blinding]⟩
instance {σ : Type} [Encode σ] : Encode (BuilderSeal σ) := ⟨fun
  | .revealed s => "R" ++ encode s
  | .concealed c => "C" ++ encode c⟩
instance {σ : Type} [Encode σ] : Encode (TypedAssigns σ) := ⟨fun
  | .declarative l => "V" ++ encode l
  | .fungible l => "F" ++ encode l
  | .structured l => "D" ++ encode l⟩
instance : Encode Signature := ⟨fun s => encFields [encode s.signer, encode s.msg]⟩
instance : Encode Genesis := ⟨fun g => encFields [encode g.ffv, encode g.schemaId,
  encode g.timestamp, encode g.issuer.s, encode g.chainNet, encode g.sealClosingStrategy,
  encode g.metadata, encode g.globals, encode g.assignments]⟩
instance : Encode Transition := ⟨fun t => encFields [encode t.ffv, encode t.contractId,
  encode t.nonce, encode t.transitionType, encode t.metadata, encode t.globals, encode t.inputs,
  encode t.assignments, encode t.signature]⟩
instance : Encode KnownTransition :=
  ⟨fun kt => encFields [encode kt.opid, encode kt.transition]⟩
instance : Encode TransitionBundle :=
  ⟨fun b => encFields [encode b.inputMap, encode b.knownTransitions]⟩
instance : Encode Mpc.MerkleProof :=
  ⟨fun p => encFields [encode p.pos, encode p.cofactor, encode p.path]⟩
instance : Encode TapScript := ⟨fun
  | .tapret c n => "T" ++ encFields [encode c, encode n]
  | .other s => "O" ++ encode s⟩
instance : Encode TapretNodePartner := ⟨fun
  | .leftNode h => "L" ++ encode h
  | .rightLeaf s => "R" ++ encode s
  | .rightBranch l r => "B" ++ encFields [encode l, encode r]⟩
instance : Encode DbcProof := ⟨fun
  | .tapret p => "T" ++ encFields [encode p.internalKey, encode p.partner, encode p.nonce]
  | .opret => "O"⟩
instance : Encode Anchor := ⟨fun a => encFields [encode a.mpcProof, encode a.dbcProof]⟩
instance : Encode SpvProof :=
  ⟨fun p => encFields [encode p.blockHeight, encode p.pos, encode p.merkle]⟩
instance : Encode WitnessBundle := ⟨fun w =>
  encFields [encode w.tx, encode w.spvProof, encode w.anchor, encode w.bundle]⟩

/-- Consignment format version (`ConsignmentVer`): only V1 decodes. -/
inductive ConsignmentVer where
  | v1
  deriving DecidableEq, Repr, Inhabited

instance : Encode ConsignmentVer := ⟨fun | .v1 => encode (1 : Nat)⟩

/-- A consignment (`Consignment`). Lean equality compares every field; rgb-ops compares the
witness bundles by witness id only. -/
structure Consignment where
  version : ConsignmentVer := .v1
  /-- `true`: transfer consignment; `false`: contract consignment. -/
  transfer : Bool
  genesis : Genesis
  bundles : List WitnessBundle := []
  deriving DecidableEq, Repr, Inhabited

namespace Consignment

def contractId (c : Consignment) : ContractId := c.genesis.contractId
def schemaId (c : Consignment) : SchemaId := c.genesis.schemaId

/-- Consignment id (`commit_id`): version, type, contract, the genesis disclose hash and every
witness bundle, all they hold. -/
def consignmentId (c : Consignment) : Digest :=
  Digest.of consignmentTag [encode c.version, encode c.transfer, encode c.contractId,
    encode c.genesis.discloseHash, encode c.bundles]

def toConsensusInput (c : Consignment) : ConsensusInput :=
  ⟨c.genesis, c.bundles.map fun w => (w.bundle, w.anchor, w.tx, w.spvProof)⟩

/-- Opouts spent by any bundle's input map (`spent_opouts`). -/
def spentOpouts (c : Consignment) : List Opout := c.bundles.flatMap (·.bundle.inputMap.keys)

/-- Known transitions none of whose outputs is spent in the consignment
(`terminal_ops`). -/
def terminalOps (c : Consignment) : List OpId :=
  let spent := c.spentOpouts
  (c.bundles.flatMap (·.bundle.knownTransitions)).filterMap fun kt =>
    let outs := (Operation.transition kt.transition).opouts
    if outs.any spent.contains then none else some kt.opid

/-- An assignment matching what a receiver looks for (`AssignmentMatch`). -/
structure AssignmentMatch where
  witnessId : Option Txid
  opout : Opout
  builderSeal : BuilderSeal GraphSeal
  deriving DecidableEq, Repr, Inhabited

/-- Assignments to given concealed seals or outpoints (`assignments_to`): a seal
matches by its concealed form (revealed or not) or, when revealed, by its
outpoint (a witness-output seal resolves to the witness of its bundle). -/
def assignmentsTo (c : Consignment) (secrets : List SecretSeal) (outpoints : List Outpoint) :
    List AssignmentMatch :=
  let matchOp (op : Operation) (w : Option Txid) : List AssignmentMatch :=
    op.assignments.toList.flatMap fun (ty, ta) =>
      ta.items.zipIdx.filterMap fun ((bs, _), no) =>
        let bySecret := secrets.contains bs.toSecret
        let byOutpoint := match bs.revealed? with
          | some s => match w with
            | some wid => outpoints.contains (s.outpointOr wid)
            | none => (s.outpoint?.map outpoints.contains).getD false
          | none => false
        if bySecret || byOutpoint then some ⟨w, ⟨op.id, ty, no.toUInt16⟩, bs⟩ else none
  -- genesis seals match as genesis seals, then become graph seals
  let genesisMatches := c.genesis.assignments.toList.flatMap fun (ty, ta) =>
    ta.items.zipIdx.filterMap fun ((bs, _), no) =>
      let bySecret := secrets.contains bs.toSecret
      let byOutpoint := (bs.revealed?.map fun s => outpoints.contains s.outpoint).getD false
      if bySecret || byOutpoint then some ⟨none, ⟨c.genesis.id, ty, no.toUInt16⟩, bs.toGraph⟩ else none
  genesisMatches ++ c.bundles.flatMap fun w =>
    w.bundle.knownTransitions.flatMap fun kt => matchOp (.transition kt.transition) (some w.witnessId)

/-- Reveal concealed seals the receiver knows (`reveal_known_seals`). -/
def revealSeals (c : Consignment) (known : List GraphSeal) : Consignment :=
  { c with bundles := c.bundles.map fun w =>
      { w with bundle := known.foldl TransitionBundle.revealSeal w.bundle } }

/-- The contract part of a consignment (`into_contract`). -/
def intoContract (c : Consignment) : Consignment := { c with transfer := false, bundles := [] }

end Consignment

/-! ## Structural bounds

The bounds RGB's types declare, which decoding applies: a consignment built in memory or read
from JSON is `UncheckedConsignment` until `intoChecked` applies them again. -/

/-- A declared bound a consignment's value breaks, named by the model where rgb-ops reports the
decoder's error at that point. -/
inductive BoundViolation where
  /-- An issuer identity not of 1 to 4 096 printable ASCII characters. -/
  | identity (op : OpId)
  | metadataTypes (op : OpId) (n : Nat)
  | globalTypes (op : OpId) (n : Nat)
  /-- A global type with no value or more than 65 535. -/
  | globalValues (op : OpId) (ty : GlobalStateType) (n : Nat)
  | inputs (op : OpId) (n : Nat)
  | assignmentTypes (op : OpId) (n : Nat)
  | assignments (op : OpId) (ty : AssignmentType) (n : Nat)
  | bundles (n : Nat)
  /-- Height 0 or above `u32`, position above `u32`, or more than 32 hashes. -/
  | spvProof (witness : Txid)
  /-- Position above `u32`, cofactor above `u16`, or more than 31 hashes. -/
  | mpcProof (witness : Txid)
  | inputMap (b : BundleId) (n : Nat)
  | knownTransitions (b : BundleId) (n : Nat)
  deriving DecidableEq, Repr

/-- Why `intoChecked` refuses a consignment (`ConsignmentConstraintError`). -/
inductive ConsignmentConstraintError where
  /-- Never arises in the model: encoding to memory does not fail. -/
  | serialize
  | deserialize (v : BoundViolation)
  /-- Never arises in the model: its types hold no bit-packed integer. -/
  | typeInvariant
  deriving DecidableEq, Repr

private def inBounds (n lo hi : Nat) : Bool := lo ≤ n && n ≤ hi

/-- An operation's metadata, globals, inputs (none for genesis) and assignments, in decoding
order. -/
def checkOpBounds (id : OpId) (metadata : Metadata) (globals : GlobalState) (inputs : Option Nat)
    (assigns : List (AssignmentType × Nat)) : Except BoundViolation Unit := do
  if metadata.size > Bound.u8 then throw (.metadataTypes id metadata.size)
  if globals.size > Bound.u8 then throw (.globalTypes id globals.size)
  for (ty, vs) in globals.toList do
    if !inBounds vs.length 1 Bound.u16 then throw (.globalValues id ty vs.length)
  if let some n := inputs then
    if !inBounds n 1 Bound.u16 then throw (.inputs id n)
  if assigns.length > Bound.u16 then throw (.assignmentTypes id assigns.length)
  for (ty, n) in assigns do
    if !inBounds n 1 Bound.u16 then throw (.assignments id ty n)

def Genesis.checkBounds (g : Genesis) : Except BoundViolation Unit := do
  if !g.issuer.valid then throw (.identity g.id)
  checkOpBounds g.id g.metadata g.globals none (g.assignments.toList.map fun (ty, a) => (ty, a.len))

def Transition.checkBounds (t : Transition) : Except BoundViolation Unit :=
  checkOpBounds t.id t.metadata t.globals (some t.inputs.size)
    (t.assignments.toList.map fun (ty, a) => (ty, a.len))

/-- A witness bundle's SPV proof, anchor and bundle, in decoding order. -/
def WitnessBundle.checkBounds (w : WitnessBundle) : Except BoundViolation Unit := do
  if let some p := w.spvProof then
    if !(inBounds p.blockHeight 1 Bound.u32 && p.pos ≤ Bound.u32 && p.merkle.length ≤ 32) then
      throw (.spvProof w.witnessId)
  let m := w.anchor.mpcProof
  if !(m.pos ≤ Bound.u32 && m.cofactor ≤ Bound.u16 && m.path.length ≤ Mpc.maxDepth) then
    throw (.mpcProof w.witnessId)
  let b := w.bundle
  if !inBounds b.inputMap.size 1 Bound.u16 then throw (.inputMap b.bundleId b.inputMap.size)
  if !inBounds b.knownTransitions.length 1 Bound.u16 then
    throw (.knownTransitions b.bundleId b.knownTransitions.length)
  for kt in b.knownTransitions do kt.transition.checkBounds

/-- Every declared bound, the first broken one in decoding order. -/
def Consignment.checkBounds (c : Consignment) : Except BoundViolation Unit := do
  c.genesis.checkBounds
  if c.bundles.length > Bound.u32 then throw (.bundles c.bundles.length)
  for w in c.bundles do w.checkBounds

/-- A consignment whose bounds were not applied (`UncheckedConsignment`). -/
structure UncheckedConsignment where
  consignment : Consignment
  deriving DecidableEq, Repr, Inhabited

/-- Apply the bounds again (`into_checked`, a strict encoding round trip). -/
def UncheckedConsignment.intoChecked (u : UncheckedConsignment) :
    Except ConsignmentConstraintError Consignment :=
  match u.consignment.checkBounds with
  | .ok () => .ok u.consignment
  | .error v => .error (.deserialize v)

/-! ## Validation of consignments -/

/-- Phase 1 with the container checks (`validate_deterministic`): a consignment
of the wrong type, or a contract consignment with bundles, is refused. -/
def Consignment.validateDeterministic (c : Consignment) (expectTransfer : Bool) (rules : SchemaRules)
    (cfg : ValidationConfig) : Except ValidationError PendingValidation := do
  if c.transfer != expectTransfer then throw (.invalidConsignment (.custom "invalid consignment type"))
  if !c.transfer && !c.bundles.isEmpty then
    throw (.invalidConsignment (.custom "contract consignment must not contain bundles"))
  Rgb.validateDeterministic rules c.toConsensusInput cfg

/-- A validated consignment and its status (`ValidConsignment`). -/
structure ValidConsignment where
  consignment : Consignment
  status : Status
  deriving DecidableEq, Repr, Inhabited

/-- A consignment that passed phase 1, with what phase 2 still has to resolve
(`PendingConsignment`). -/
structure PendingConsignment where
  consignment : Consignment
  pending : PendingValidation
  deriving DecidableEq, Repr, Inhabited

/-- Phase 1 keeping the consignment (`Consignment::validate_deterministic`). -/
def Consignment.validatePending (c : Consignment) (expectTransfer : Bool) (rules : SchemaRules)
    (cfg : ValidationConfig) : Except ValidationError PendingConsignment :=
  (c.validateDeterministic expectTransfer rules cfg).map (⟨c, ·⟩)

/-- The valid consignment once everything is resolved (`PendingConsignment::finalize`). -/
def PendingConsignment.finalize (p : PendingConsignment) : ValidConsignment :=
  ⟨p.consignment, p.pending.finalize⟩

/-- Full validation (`Consignment::validate`): phase 1, then every witness
resolved, then refused if a routine pushed a claim (claims need the two-phase API). -/
def Consignment.validate (c : Consignment) (expectTransfer : Bool) (rules : SchemaRules) (r : Resolver)
    (cfg : ValidationConfig) : Except ValidationError ValidConsignment := do
  let pv ← c.validateDeterministic expectTransfer rules cfg
  let pv ← pv.resolveAll r
  if !pv.pendingClaims.isEmpty then throw (.pendingClaims pv.pendingClaims.length)
  return ⟨c, pv.finalize⟩

/-- Validation that also confirms claims with a claim checker (the two-phase API
with `resolve_all_claims`): claims go in `Claim` order, and the first unconfirmed one is
refused with its operation. -/
def Consignment.validateWithClaims (c : Consignment) (expectTransfer : Bool) (rules : SchemaRules)
    (r : Resolver) (cfg : ValidationConfig) (confirmed : Claim → Bool) :
    Except (ValidationError ⊕ OpId) ValidConsignment := do
  let pv ← (c.validateDeterministic expectTransfer rules cfg).mapError Sum.inl
  let pv ← (pv.resolveAll r).mapError Sum.inl
  let mut pv := pv
  for cl in pv.unresolvedClaims do
    if !confirmed cl then throw (Sum.inr cl.opid)
    pv ← (pv.resolveClaim cl).mapError Sum.inl
  return ⟨c, pv.finalize⟩

/-! ## Fascia and seal witnesses -/

/-- A witness as the stash keeps it (`SealWitness`): the transaction, what it knows of
the MPC tree it commits to, the DBC proof and an optional SPV proof. -/
structure SealWitness where
  tx : Tx
  mpcBlock : Mpc.MerkleBlock
  dbcProof : DbcProof
  spvProof : Option SpvProof := none
  deriving DecidableEq, Repr, Inhabited

/-- What a completed PSBT exports for the stash (`Fascia`): the seal witness and
one bundle per contract. -/
structure Fascia where
  sealWitness : SealWitness
  bundles : OrdMap ContractId TransitionBundle
  deriving DecidableEq, Repr, Inhabited

def Fascia.witnessId (f : Fascia) : Txid := f.sealWitness.tx.txid

/-- The fascia with its witness transaction replaced (`update_witness_tx`). -/
def Fascia.updateWitnessTx (f : Fascia) (tx : Tx) : Fascia :=
  { f with sealWitness := { f.sealWitness with tx } }

/-- Anchor of one contract's bundle in a seal witness: the proof of its revealed leaf
(`to_merkle_proof`) with the DBC proof. -/
def SealWitness.anchor? (w : SealWitness) (cid : ContractId) : Option Anchor :=
  (w.mpcBlock.proof? cid).map fun p => ⟨p, w.dbcProof⟩

end Rgb
