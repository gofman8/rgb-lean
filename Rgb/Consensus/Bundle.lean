import Rgb.Consensus.Operation

/-!
# Transition bundles

All transitions of one contract that a witness transaction closes seals for go
into one bundle. The bundle maps every spent opout to the transition that spends
it; its id commits to that map only, so a party can receive the bundle with only
the transitions it needs (the others stay unknown) and still check the
commitment. Transitions of a bundle may spend each other's outputs.
-/

namespace Rgb

/-- A transition revealed inside a bundle, with its id. -/
structure KnownTransition where
  opid : OpId
  transition : Transition
  deriving DecidableEq, Repr, Inhabited

/-- `TransitionBundle`: input map of 1 to 65535 entries and 1 to 65535 known transitions. -/
structure TransitionBundle where
  inputMap : OrdMap Opout OpId
  knownTransitions : List KnownTransition
  deriving DecidableEq, Repr, Inhabited

/-- Ways a transition does not fit a bundle. -/
inductive BundleError where
  /-- The transition is not referenced by the input map (`UnrelatedTransition`). -/
  | unrelatedTransition (opid : OpId)
  /-- A known transition is not referenced by the input map (`UnrelatedTransitions`). -/
  | unrelatedTransitions
  deriving DecidableEq, Repr

namespace TransitionBundle

/-- The bundle id commits to the input map only. -/
def bundleId (b : TransitionBundle) : BundleId :=
  ⟨Digest.of Tag.bundle [encode b.inputMap]⟩

def inputMapOpids (b : TransitionBundle) : OrdSet OpId := OrdSet.ofList b.inputMap.values

def knownOpids (b : TransitionBundle) : OrdSet OpId :=
  OrdSet.ofList (b.knownTransitions.map (·.opid))

/-- Every known transition is referenced by the input map (`check_opid_commitments`). -/
def checkOpidCommitments (b : TransitionBundle) : Except BundleError Unit :=
  if b.knownOpids.isSubset b.inputMapOpids then .ok () else .error .unrelatedTransitions

def knows (b : TransitionBundle) (opid : OpId) : Bool := b.knownTransitions.any (·.opid == opid)

def transition? (b : TransitionBundle) (opid : OpId) : Option Transition :=
  (b.knownTransitions.find? (·.opid == opid)).map (·.transition)

/-- Sort known transitions depth first (`sort_known_transitions`): from each in order, its
unsorted parents in the bundle go before it, the first in input (`Opout`) order first;
transitions that do not spend from each other can change places. -/
def sortKnown (b : TransitionBundle) : TransitionBundle :=
  -- a stack of opids to place; a step pushes a parent, places the top, or drops a placed one
  let rec walk (fuel : Nat) (stack : List OpId) (unsorted sorted : List KnownTransition) :
      List KnownTransition × List KnownTransition :=
    match fuel, stack with
    | 0, _ | _, [] => (unsorted, sorted)
    | fuel + 1, top :: rest =>
      match unsorted.find? (·.opid == top) with
      | none => walk fuel rest unsorted sorted
      | some kt =>
        match kt.transition.inputs.toList.find? (fun i => unsorted.any (·.opid == i.op)) with
        | some i => walk fuel (i.op :: stack) unsorted sorted
        | none => walk fuel rest (unsorted.filter (·.opid != top)) (sorted ++ [kt])
  let kts := b.knownTransitions
  let (rest, sorted) := kts.foldl (fun (acc : List KnownTransition × List KnownTransition) kt =>
    walk (3 * kts.length + 2) [kt.opid] acc.1 acc.2) (kts, [])
  { b with knownTransitions := sorted ++ rest }

/-- Reveal a transition the input map references (`reveal_transition`): returns
whether it was added. It goes last, and the known transitions are sorted again
when one of them spends from it. -/
def revealTransition (b : TransitionBundle) (t : Transition) :
    Except BundleError (TransitionBundle × Bool) :=
  let opid := t.id
  if !(b.inputMapOpids.contains opid) then .error (.unrelatedTransition opid)
  else if b.knows opid then .ok (b, false)
  else
    let hasKnownChild := b.inputMap.toList.any fun (o, child) => o.op == opid && b.knows child
    let b' : TransitionBundle :=
      { b with knownTransitions := b.knownTransitions ++ [KnownTransition.mk opid t] }
    .ok (if hasKnownChild then b'.sortKnown else b', true)

/-- Keep only the transition `opid`, concealing the others (`to_concealed_except`). -/
def concealedExcept (b : TransitionBundle) (opid : OpId) : Except BundleError TransitionBundle :=
  match b.knownTransitions.filter (·.opid == opid) with
  | [] => .error (.unrelatedTransition opid)
  | kts => .ok { b with knownTransitions := kts }

/-- Reveal a seal wherever its concealed form appears (`reveal_seal`). -/
def revealSeal (b : TransitionBundle) (s : GraphSeal) : TransitionBundle :=
  { b with knownTransitions := b.knownTransitions.map fun kt =>
      { kt with transition := { kt.transition with
          assignments := kt.transition.assignments.mapValues
            (TypedAssigns.mapSeals (·.reveal s)) } } }

/-- Build a bundle from transitions: each input of each transition maps to it. -/
def ofTransitions (ts : List Transition) : TransitionBundle :=
  { inputMap := OrdMap.ofList (ts.flatMap fun t => t.inputs.toList.map (·, t.id))
    knownTransitions := ts.map fun t => ⟨t.id, t⟩ }

end TransitionBundle

/-- The revealed part of a bundle (`BundleDisclosure`): its id and the set of the disclose
hashes of its known transitions. -/
structure BundleDisclosure where
  id : BundleId
  knownTransitions : OrdSet DiscloseHash
  deriving DecidableEq, Repr, Inhabited

/-- Disclose a bundle (`TransitionBundle::disclose`). -/
def TransitionBundle.disclose (b : TransitionBundle) : BundleDisclosure :=
  ⟨b.bundleId, OrdSet.ofList (b.knownTransitions.map (·.transition.discloseHash))⟩

/-- The bundle's disclose hash (`disclose_hash`). -/
def TransitionBundle.discloseHash (b : TransitionBundle) : DiscloseHash :=
  let d := b.disclose
  ⟨Digest.of Tag.disclose [encode d.id, encode d.knownTransitions]⟩

end Rgb
