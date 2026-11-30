import Rgb.Ops.Consignment
import Rgb.Ops.State

/-!
# RGB data in a PSBT (`rgb-psbt-utils`)

A wallet colors a PSBT by storing in it the transitions it creates, for each
contract a map from every spent opout to the transition spending it, the
commitment method, and on the host output the MPC messages and entropy.
Committing (`rgb_commit`) groups the transitions into one bundle per contract,
puts one MPC message per contract on the host output, builds the MPC tree,
writes its commitment into the first `OP_RETURN` output, takes the host flag off
that output, and returns the fascia.

Pushing a transition that spends an opout another transition already spends is
a double spend and is refused; pushing transitions is all or nothing. The model
flags at most one opret host and no tapret host.
-/

namespace Rgb

/-- Errors of RGB PSBT operations (`RgbPsbtError`, `DbcPsbtError`, `MpcPsbtError`). -/
inductive PsbtError where
  | doubleSpend
  /-- A pushed transition does not merge with the copy already present. -/
  | unrelatedTransitions (stored pushed : OpId) (e : MergeRevealError)
  | noContracts
  | noContractConsumers
  | invalidTransitionsNumber (c : ContractId) (n : Nat)
  | invalidInputsNumber (n : Nat)
  | noCloseMethod
  | noHostOutput (m : DbcMethod)
  | noProperOutput (m : DbcMethod)
  | txOutputsModifiable
  | opretProhibited
  | outputAlreadyHasCommitment
  | finalized
  | mpc (e : Mpc.MpcError)
  deriving DecidableEq, Repr

/-- A PSBT with its RGB data. -/
structure RgbPsbt where
  tx : Tx
  /-- Transitions by id (`RGB/0x01`). -/
  transitions : List (OpId × Transition) := []
  /-- Per contract, the spent opouts and the transition spending each (`RGB/0x04`). -/
  consumers : List (ContractId × OrdMap Opout OpId) := []
  /-- Commitment method (`RGB/0x02`). -/
  closeMethod : Option DbcMethod := none
  /-- Output flagged as the opret host. -/
  opretHost : Option Nat := none
  mpcEntropy : Option UInt64 := none
  /-- Outputs holding an MPC commitment (`MPC/0x10`). -/
  mpcCommitments : List Nat := []
  /-- Outputs may still change (PSBT global `tx_modifiable`). -/
  modifiable : Bool := false
  deriving Repr, Inhabited

namespace RgbPsbt

def consumersOf (p : RgbPsbt) (c : ContractId) : OrdMap Opout OpId :=
  ((p.consumers.find? (·.1 == c)).map (·.2)).getD {}

/-- Add transitions (`push_rgb_transitions`): a transition already present must merge with
the pushed copy, and stays as it is; every spent opout gets its spender, and an opout spent by
another transition is a double spend. Returns the number of transitions added. -/
def pushTransitions (p : RgbPsbt) (ts : List Transition) : Except PsbtError (RgbPsbt × Nat) := do
  let mut q := p
  let mut added := 0
  for t in ts do
    let opid := t.id
    match q.transitions.find? (·.1 == opid) with
    | some (_, stored) =>
      if let .error e := t.mergeReveal stored then throw (.unrelatedTransitions stored.id opid e)
    | none =>
      q := { q with transitions := q.transitions ++ [(opid, t)] }
      added := added + 1
    let mut cons := q.consumersOf t.contractId
    for i in t.inputs.toList do
      match cons.find? i with
      | some other => if other != opid then throw .doubleSpend
      | none => cons := cons.insert i opid
    q := { q with consumers := (q.consumers.filter (·.1 != t.contractId)) ++ [(t.contractId, cons)] }
  return (q, added)

/-- Flag the first `OP_RETURN` output as opret host, adding one at index 0 when
there is none (`set_opret_host`). -/
def setOpretHost (p : RgbPsbt) : RgbPsbt :=
  match p.tx.outputs.findIdx? (·.script.isOpReturn) with
  | some i => { p with opretHost := some i }
  | none =>
    let tx := { p.tx with outputs := ⟨0, .opReturn none⟩ :: p.tx.outputs }
    { p with tx, opretHost := some 0, mpcCommitments := p.mpcCommitments.map (· + 1) }

/-- One bundle per contract, in contract id order: its consumer map as input map, its known
transitions parents first (`rgb_bundles`), sorted depth first from the spenders in input-map
order (rgb-psbt-utils starts from them in hash-map order). -/
def bundles (p : RgbPsbt) : Except PsbtError (List (ContractId × TransitionBundle)) := do
  let mut out : List (ContractId × TransitionBundle) := []
  for (c, cons) in p.consumers.mergeSort fun a b => compare a.1 b.1 != .gt do
    if cons.isEmpty then throw .noContractConsumers
    if cons.size > Bound.u16 then throw (.invalidInputsNumber cons.size)
    let opids := cons.values.eraseDups
    let known := opids.filterMap fun o =>
      (p.transitions.find? (·.1 == o)).map fun (_, t) => KnownTransition.mk o t
    if known.isEmpty || known.length > Bound.u16 then
      throw (.invalidTransitionsNumber c known.length)
    let b : TransitionBundle := { inputMap := cons, knownTransitions := known }
    out := out ++ [(c, b.sortKnown)]
  return out

/-- Commit (`rgb_commit`), checking in rgb-psbt-utils' order: bundles, close method, host output
(final once it holds an MPC commitment), contracts, unmodifiable outputs, a first `OP_RETURN`
output, its MPC tree, and that output being the host, which then holds the commitment and
loses the host flag. -/
def commit (p : RgbPsbt) : Except PsbtError (RgbPsbt × Fascia) := do
  let bs ← p.bundles
  let some m := p.closeMethod | throw .noCloseMethod
  let flagged := if m == .opretFirst then p.opretHost else none
  let some host := flagged.filter (· < p.tx.outputs.length) | throw (.noHostOutput m)
  if !bs.isEmpty && p.mpcCommitments.contains host then throw .finalized
  if bs.isEmpty then throw .noContracts
  if p.modifiable then throw .txOutputsModifiable
  let some i := p.tx.outputs.findIdx? (·.script.isOpReturn) | throw (.noProperOutput m)
  -- the MPC messages are on the host output only
  let msgs := if i == host then OrdMap.ofList (bs.map fun (c, b) => (c, b.bundleId)) else {}
  let tree ← (Mpc.MerkleTree.tryCommit msgs (p.mpcEntropy.getD 0)).mapError .mpc
  if p.mpcCommitments.contains i then throw .finalized
  if i != host then throw .opretProhibited
  let tx := p.tx.withOpretCommitment tree.commitment
  let witness : SealWitness := ⟨tx, .ofTree tree, .opret, none⟩
  let q := { p with tx, opretHost := none, mpcCommitments := p.mpcCommitments ++ [i] }
  return (q, ⟨witness, OrdMap.ofList bs⟩)

end RgbPsbt

end Rgb
