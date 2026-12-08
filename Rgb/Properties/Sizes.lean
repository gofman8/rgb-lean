import Rgb.Lib.RustOnly

/-!
# Byte-size bounds

The bounds rgb-ops, rgb-psbt-utils and rgb-lib put on encoded sizes, each failing exactly past
its bound: a transition pushed to a PSBT (`TransitionTooBig`), a stripped PSBT read back
(`check_psbt_parsable`) and a fascia file read (`load_fascia`, `fascia_from_file`).
-/

namespace Rgb

open Rgb.Lib

/-- `to_strict_serialized::<U24>` of a transition fails exactly past `Bound.u24` bytes. -/
theorem serializeTransition_fails_iff (o : OpId) (t : Transition) :
    RgbPsbt.serializeTransition o t = .error (.transitionTooBig o) ↔ Bound.u24 < t.strictLen := by
  unfold RgbPsbt.serializeTransition
  split <;> simp_all

/-- Pushing a transition the PSBT does not hold fails with `TransitionTooBig` when its strict
encoding passes the bound, before its inputs are checked. -/
theorem pushTransitions_tooBig (p : RgbPsbt) (t : Transition)
    (h : p.rgbTransition t.id = .ok none) (hs : Bound.u24 < t.strictLen) :
    p.pushTransitions [t] = .error (.transitionTooBig t.id) := by
  unfold RgbPsbt.pushTransitions
  simp [List.forIn_cons, h, RgbPsbt.serializeTransition, hs, OrdMap.contains,
    OrdMap.find?, EmptyCollection.emptyCollection, OrdMap.empty, bind, Except.bind, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem digest_compare_self (d : Digest) : compare d d = .eq := by
  cases d; simp [compare, instOrdDigest.ord]
  exact ⟨Std.ReflCmp.compare_self (cmp := compare), Std.ReflCmp.compare_self (cmp := compare)⟩

private theorem opid_compare_self (o : OpId) : compare o o = .eq := by
  cases o; rename_i d; simp [compare, instOrdOpId.ord]; exact digest_compare_self d

private theorem find?_nil {κ ν : Type} [Ord κ] (k : κ) : (⟨[]⟩ : OrdMap κ ν).find? k = none := rfl

private theorem find?_insert_nil (k : OpId) (v : Transition) :
    ((⟨[]⟩ : OrdMap OpId Transition).insert k v).find? k = some v := by
  show Option.map (fun x => x.2) (List.find? (fun p => compare p.1 k == .eq) [(k, v)]) = some v
  simp [opid_compare_self]

/-- Pushing a transition the PSBT holds sizes the copy merged with the stored one: it fails with
`TransitionTooBig` when that copy's strict encoding passes the bound. -/
theorem pushTransitions_mergedTooBig (p : RgbPsbt) (t s m : Transition)
    (h : p.rgbTransition t.id = .ok (some s)) (hm : t.mergeReveal s = .ok m)
    (hs : Bound.u24 < m.strictLen) :
    p.pushTransitions [t] = .error (.transitionTooBig t.id) := by
  unfold RgbPsbt.pushTransitions
  simp [List.forIn_cons, h, hm, find?_insert_nil, RgbPsbt.serializeTransition, hs,
    OrdMap.contains, EmptyCollection.emptyCollection, OrdMap.empty, find?_nil, bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- `check_psbt_parsable` passes exactly when the PSBT's global map fits `MAX_VEC_SIZE` bytes. -/
theorem checkPsbtParsable_ok_iff (p : Psbt) (u : Bool) :
    checkPsbtParsable p u = .ok () ↔ p.globalMapLen u ≤ maxVecSize := by
  unfold checkPsbtParsable
  split <;> simp_all [Nat.not_lt]

/-- `load_fascia` of a file that is exactly one fascia fails exactly when the fascia's encoding
passes `FASCIA_MAX_LEN` bytes. -/
theorem loadFascia_exact (path : String) (n : Nat) (fa : Fascia) :
    RustOnly.loadFascia path (.file n (some fa) false) =
      if NoWallet.fasciaMaxLen < NoWallet.fasciaStrictLen fa then
        .error (.internal s!"cannot read fascia {path}: {RustOnly.invalidInput}")
      else .ok fa := by
  simp only [RustOnly.loadFascia, gt_iff_lt]
  split <;> simp_all

/-- `fascia_from_file` of a file within its size limit that is exactly one fascia refuses it
exactly when the fascia's encoding passes `FASCIA_MAX_LEN` bytes. -/
theorem fasciaFromFile_exact (path : String) (n maxSize : Nat) (fa : Fascia) (h : n ≤ maxSize) :
    NoWallet.fasciaFromFile path (.file n (some fa) false) maxSize =
      if NoWallet.fasciaMaxLen < NoWallet.fasciaStrictLen fa then .error (.invalidFilePath path)
      else .ok fa := by
  simp only [NoWallet.fasciaFromFile, gt_iff_lt, Nat.not_lt.mpr h, ite_false]
  split <;> simp_all

end Rgb
