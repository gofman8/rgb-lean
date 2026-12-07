import Rgb.Consensus.Bundle
import Rgb.Consensus.Occurrences
import Rgb.Consensus.Validation
import Rgb.Properties.Commitments

/-!
# Seals, ids, occurrences and schema rules: expected behaviour

Statements about the model that hold for every input.
-/

namespace Rgb

/-- An occurrence accepts exactly the counts between its minimum and maximum. -/
theorem Occurrences.check_ok_iff (o : Occurrences) (n : Nat) :
    o.check n = .ok () ↔ o.minValue ≤ n ∧ n ≤ o.maxValue := by
  unfold Occurrences.check
  by_cases h : o.minValue ≤ n ∧ n ≤ o.maxValue
  · simp [h.1, h.2]
  · constructor
    · intro hc
      by_cases h1 : o.minValue ≤ n <;> by_cases h2 : n ≤ o.maxValue <;> simp_all
    · intro hc; exact absurd hc h

/-- Revealing a seal never changes the concealed form. -/
theorem BuilderSeal.reveal_toSecret {σ : Type} [SealKind σ] (b : BuilderSeal σ) (s : σ) :
    (b.reveal s).toSecret = b.toSecret := by
  cases b with
  | revealed x => rfl
  | concealed c =>
    simp only [BuilderSeal.reveal]
    split
    · next h => simp [BuilderSeal.toSecret, eq_of_beq h]
    · rfl

/-- Concealing a seal keeps its concealed form. -/
theorem BuilderSeal.conceal_toSecret {σ : Type} [SealKind σ] (b : BuilderSeal σ) :
    b.conceal.toSecret = b.toSecret := rfl

/-- Validation accepts the closing of a transition's input seals, given as outpoints, only when
the witness spends every one of them, its first `OP_RETURN` or taproot output is of the anchor's
method, and the anchor's proofs put the bundle's commitment in it. -/
theorem validateSealClosing_ok (cid : ContractId) (bid : BundleId) (tx : Tx) (anchor : Anchor)
    (seals : List Outpoint) (h : validateSealClosing cid bid tx anchor seals = .ok ()) :
    (∀ o ∈ seals, tx.spends o = true) ∧ (∃ i, dbcOutput? tx = some (i, anchor.dbcProof.method)) ∧
      ∃ c, anchor.mpcProof.convolve cid bid = .ok c ∧ anchor.dbcProof.verify c tx = .ok () := by
  unfold validateSealClosing at h
  cases hc : anchor.mpcProof.convolve cid bid with
  | error e => simp [hc] at h; contradiction
  | ok c =>
    simp only [hc, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hf : (seals.mergeSort fun a b => compare a b != .gt).find? (!tx.spends ·) with
    | some o => simp [hf] at h
    | none =>
      simp only [hf] at h
      cases hv : anchor.dbcProof.verify c tx with
      | error e => cases e <;> simp [hv] at h <;> contradiction
      | ok u =>
        cases u
        refine ⟨fun o ho => ?_, DbcProof.verify_ok_output _ _ _ hv, c, rfl, hv⟩
        have := List.find?_eq_none.mp hf o (List.mem_mergeSort.mpr ho)
        simpa using this

/-- A bind that succeeds has a first step that succeeds. -/
private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A loop that throws on the elements where `p` holds succeeds only when `p` holds for none. -/
private theorem forIn_throw_ok {α ε : Type} {xs : List α} {p : α → Bool} {e : α → ε}
    {u : PUnit}
    (h : (forIn xs PUnit.unit fun x (_ : PUnit) =>
      if p x = true then do
        throw (e x)
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit) : Except ε PUnit) = .ok u) :
    ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    intro x hx
    simp only [List.forIn_cons] at h
    by_cases ha : p a = true
    · simp [ha] at h
      cases h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
      cases hx with
      | head => simpa using ha
      | tail _ hx => exact ih h x hx

/-- A reach that succeeds reaches every id on its stack, keeps every id reached before, and adds
only ids of given libraries. -/
theorem SchemaRules.reach_ok {scripts : List Lib} :
    ∀ {fuel : Nat} {stack reached res : List String},
    SchemaRules.reach scripts fuel stack reached = .ok res →
    (∀ x ∈ stack, x ∈ res) ∧ (∀ x ∈ reached, x ∈ res) ∧
      (∀ x ∈ res, x ∈ reached ∨ (scripts.find? (·.id == x)).isSome) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack reached res h
    cases stack with
    | nil =>
      simp only [SchemaRules.reach, Except.ok.injEq] at h; subst h
      exact ⟨by simp, fun _ hx => hx, fun _ hx => Or.inl hx⟩
    | cons id _ => simp [SchemaRules.reach] at h
  | succ fuel ih =>
    intro stack reached res h
    cases stack with
    | nil =>
      simp only [SchemaRules.reach, Except.ok.injEq] at h; subst h
      exact ⟨by simp, fun _ hx => hx, fun _ hx => Or.inl hx⟩
    | cons id stack =>
      simp only [SchemaRules.reach] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := ih h
        refine ⟨?_, h2, h3⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h2 x (by simpa using hc)
        · exact h1 x hx
      · split at h
        · cases h
        · rename_i lib hf
          obtain ⟨h1, h2, h3⟩ := ih h
          refine ⟨?_, fun x hx => h2 x (List.mem_cons_of_mem _ hx), ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact h2 x List.mem_cons_self
            · exact h1 x (List.mem_append_right _ hx)
          · intro x hx
            rcases h3 x hx with hr | hs
            · rcases List.mem_cons.mp hr with rfl | hr
              · exact Or.inr (by simp [hf])
              · exact Or.inl hr
            · exact Or.inr hs

/-- Rules that `SchemaRules.make` builds hold the library of every routine of their schema, so
the validator finds each routine's library and never fails with `missingScript`. -/
theorem SchemaRules.make_finds_routines {s : Schema} {scripts : List Lib} {r : SchemaRules}
    (h : SchemaRules.make s scripts = .ok r) (site : LibSite) (hs : site ∈ r.schema.libSites) :
    (r.scripts.find? (·.id == site.lib)).isSome := by
  unfold SchemaRules.make at h
  obtain ⟨_, h1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have hr : r = ⟨s, scripts⟩ := by
    split at h
    · cases h
    · cases h; rfl
  subst hr
  have hl : site.lib ∈ (s.libSites.map (·.lib)).reverse := by
    simp only [List.mem_reverse, List.mem_map]
    exact ⟨site, hs, rfl⟩
  obtain ⟨h1, -, h3⟩ := SchemaRules.reach_ok h1
  simpa using h3 _ (h1 _ hl)

/-- Revealing a seal inside a bundle keeps the bundle id. -/
theorem TransitionBundle.revealSeal_bundleId (b : TransitionBundle) (s : GraphSeal) :
    (b.revealSeal s).bundleId = b.bundleId := rfl

private theorem items_mapSeals_toSecret {σ : Type} [SealKind σ] (ta : TypedAssigns σ)
    (f : BuilderSeal σ → BuilderSeal σ) (hf : ∀ b, (f b).toSecret = b.toSecret) :
    (ta.mapSeals f).items.map (fun p => (p.1.toSecret, p.2)) =
      ta.items.map (fun p => (p.1.toSecret, p.2)) := by
  cases ta with
  | declarative l => simp [TypedAssigns.mapSeals, TypedAssigns.items, hf]
  | fungible l => simp [TypedAssigns.mapSeals, TypedAssigns.items, hf]
  | structured l => simp [TypedAssigns.mapSeals, TypedAssigns.items, hf]

private theorem leaves_eq {σ : Type} [SealKind σ] (ta : TypedAssigns σ) (ty : AssignmentType) :
    ta.items.map (fun p => encode ty ++ encode p.2 ++ encode p.1.toSecret) =
      (ta.items.map (fun p => (p.1.toSecret, p.2))).map
        (fun q => encode ty ++ encode q.2 ++ encode q.1) := by
  simp

/-- Mapping seals without changing their concealed forms keeps the commitment leaves of
assignments. -/
theorem assignmentLeaves_mapSeals {σ : Type} [SealKind σ] (a : Assignments σ)
    (f : BuilderSeal σ → BuilderSeal σ) (hf : ∀ b, (f b).toSecret = b.toSecret) :
    assignmentLeaves (a.mapValues (TypedAssigns.mapSeals f)) = assignmentLeaves a := by
  have key : ∀ (l : List (AssignmentType × TypedAssigns σ)),
      (l.map (fun (k, v) => (k, TypedAssigns.mapSeals f v))).flatMap
          (fun (ty, ta) => ta.items.map fun (s, st) =>
            encode ty ++ encode st ++ encode s.toSecret)
        = l.flatMap
          (fun (ty, ta) => ta.items.map fun (s, st) =>
            encode ty ++ encode st ++ encode s.toSecret) := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨ty, ta⟩ := hd
      simp only [List.map_cons, List.flatMap_cons, ih]
      congr 1
      have h1 := leaves_eq (ta.mapSeals f) ty
      have h2 := leaves_eq ta ty
      have h3 := items_mapSeals_toSecret ta f hf
      rw [h1, h2, h3]
  simp only [assignmentLeaves, OrdMap.mapValues]
  rw [key]

/-- A transition id commits to concealed seals only: mapping the seals without changing their
concealed forms keeps it. -/
theorem Transition.id_mapSeals (t : Transition) (f : BuilderSeal GraphSeal → BuilderSeal GraphSeal)
    (hf : ∀ b, (f b).toSecret = b.toSecret) :
    { t with assignments := t.assignments.mapValues (TypedAssigns.mapSeals f) }.id = t.id := by
  simp only [Transition.id, assignmentLeaves_mapSeals _ f hf]

/-- A genesis id commits to concealed seals only, as a transition id does. -/
theorem Genesis.id_mapSeals (g : Genesis) (f : BuilderSeal GenesisSeal → BuilderSeal GenesisSeal)
    (hf : ∀ b, (f b).toSecret = b.toSecret) :
    { g with assignments := g.assignments.mapValues (TypedAssigns.mapSeals f) }.id = g.id := by
  simp only [Genesis.id, assignmentLeaves_mapSeals _ f hf]

/-- Concealing every seal of a transition keeps its id. -/
theorem Transition.id_conceal (t : Transition) :
    { t with assignments := t.assignments.mapValues (TypedAssigns.mapSeals BuilderSeal.conceal) }.id
      = t.id :=
  t.id_mapSeals _ BuilderSeal.conceal_toSecret

/-- Revealing a seal wherever its concealed form appears in a transition keeps its id. -/
theorem Transition.id_reveal (t : Transition) (s : GraphSeal) :
    { t with assignments := t.assignments.mapValues (TypedAssigns.mapSeals (·.reveal s)) }.id
      = t.id :=
  t.id_mapSeals _ (BuilderSeal.reveal_toSecret · s)

/-- Concealing every seal of a genesis keeps its id. -/
theorem Genesis.id_conceal (g : Genesis) :
    { g with assignments := g.assignments.mapValues (TypedAssigns.mapSeals BuilderSeal.conceal) }.id
      = g.id :=
  g.id_mapSeals _ BuilderSeal.conceal_toSecret

/-- Revealing a seal wherever its concealed form appears in a genesis keeps its id. -/
theorem Genesis.id_reveal (g : Genesis) (s : GenesisSeal) :
    { g with assignments := g.assignments.mapValues (TypedAssigns.mapSeals (·.reveal s)) }.id
      = g.id :=
  g.id_mapSeals _ (BuilderSeal.reveal_toSecret · s)

/-- Revealing a seal in a bundle keeps each known transition's opid and its transition's id, so
a bundle whose known transitions carry their own ids still does after it. -/
theorem TransitionBundle.revealSeal_ids (b : TransitionBundle) (s : GraphSeal) :
    (b.revealSeal s).knownTransitions.map (fun kt => (kt.opid, kt.transition.id)) =
      b.knownTransitions.map (fun kt => (kt.opid, kt.transition.id)) := by
  simp only [TransitionBundle.revealSeal, List.map_map]
  apply List.map_congr_left
  intro kt _
  simp only [Function.comp, Transition.id_reveal]

end Rgb
