import Rgb.Lib.Invariants
import Rgb.Lib.Refresh

/-!
# Wallet invariants: what holds for every wallet, and what the calls keep

The functions that write batch statuses log each change, an edge of the status machine when their
callers move a batch along one: failing a fallible batch, an end moving the batch its begin saved.
`delete_transfers` changes no status and deletes failed batches only; it and failing a batch keep
the reservation rule. Every wallet keeps rgb-lib's rule that unspendable allocations are settled
ones. The calls that drive statuses through these functions (refresh, `fail_transfers`, the
out-of-band exchange, the ends, multisig processing) are not proved here: every status change of
every scenario wallet is checked against the status machine instead (`Lib.Invariants`).
-/

namespace Rgb.Lib

/-- `d'` holds the status log of `d` followed by edges of the status machine only. -/
def Db.logGrowsByEdges (d d' : Db) : Prop :=
  ∃ new, d'.statusLog = d.statusLog ++ new ∧
    ∀ e ∈ new, canStep e.incoming e.src e.dst = true

/-- A log that stays grows by no edge. -/
theorem Db.logGrowsByEdges_of_eq {d d' : Db} (h : d'.statusLog = d.statusLog) :
    d.logGrowsByEdges d' :=
  ⟨[], by simp [h], by simp⟩

/-- Two steps that log edges log edges. -/
theorem Db.logGrowsByEdges_trans {d₁ d₂ d₃ : Db} (h₁ : d₁.logGrowsByEdges d₂)
    (h₂ : d₂.logGrowsByEdges d₃) : d₁.logGrowsByEdges d₃ := by
  obtain ⟨n₁, e₁, k₁⟩ := h₁
  obtain ⟨n₂, e₂, k₂⟩ := h₂
  refine ⟨n₁ ++ n₂, by simp [e₂, e₁], fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact k₁ e h
  · exact k₂ e h

/-- Adding a batch logs its creation, an edge when the status machine creates batches of its side
with its status. -/
theorem Db.addBatch_edges (d : Db) (b : DbBatchTransfer)
    (h : canStep b.incoming none b.status = true) : d.logGrowsByEdges (d.addBatch b) :=
  ⟨[⟨b.idx, b.incoming, none, b.status⟩], rfl, by simp [h]⟩

/-- Setting a status logs the change, an edge when the status machine has it. -/
theorem Db.setBatchStatus_edges (d : Db) (i : Nat) (st : TransferStatus) (now : Nat)
    (h : ∀ b, d.batch? i = some b → b.status ≠ st →
      canStep b.incoming (some b.status) st = true) :
    d.logGrowsByEdges (d.setBatchStatus i st now) := by
  unfold Db.setBatchStatus
  cases hb : d.batch? i with
  | none => exact ⟨[], by simp, by simp⟩
  | some b =>
    by_cases hs : b.status = st
    · exact ⟨[], by simp [hs], by simp⟩
    · exact ⟨[⟨i, b.incoming, some b.status, st⟩], by simp [hs], by simp [h b hb hs]⟩

/-- A fallible status the status machine gives a side can fail on that side. -/
theorem canStep_failed (incoming : Bool) (s : TransferStatus) (h : s.isFallible = true)
    (hs : edges.any (fun e => e.incoming == incoming && e.dst == s) = true) :
    canStep incoming (some s) .failed = true := by
  cases incoming <;> cases s <;> revert h hs <;> decide

/-- Failing a batch logs an edge when its status can fail. -/
theorem Wallet.failBatch_edges (w : Wallet) (now bi : Nat)
    (h : ∀ b, w.db.batch? bi = some b → b.status ≠ .failed →
      canStep b.incoming (some b.status) .failed = true) :
    w.db.logGrowsByEdges (w.failBatch now bi).db := by
  obtain ⟨n, e, k⟩ := w.db.setBatchStatus_edges bi .failed now h
  exact ⟨n, by simpa [Wallet.failBatch] using e, k⟩

/-- Setting a batch's status logs an edge when the status machine has the change. -/
theorem Wallet.setStatus_edges (w : Wallet) (bi : Nat) (st : TransferStatus) (now : Nat)
    (h : ∀ b, w.db.batch? bi = some b → b.status ≠ st →
      canStep b.incoming (some b.status) st = true) :
    w.db.logGrowsByEdges (w.setStatus bi st now).db := by
  simpa [Wallet.setStatus] using w.db.setBatchStatus_edges bi st now h

/-- A sum over a filtered list is at most the sum over the list. -/
theorem sum_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hp : p a <;> simp [hp] <;> omega

/-- The unspendable allocations of an asset are settled ones: rgb-lib's
`unspendable allocations are a subset of settled ones` never fails. -/
theorem Wallet.unspendable_le_settled (w : Wallet) (a : String) (now : Option Nat) :
    (w.balanceSums a now).unspendable ≤ (w.balanceSums a now).settled := by
  simp only [Wallet.balanceSums]
  exact sum_filter_le _ _ _

/-- A fold of steps that keep the status log keeps it. -/
theorem foldl_statusLog {α : Type} (f : Db → α → Db)
    (hf : ∀ d a, (f d a).statusLog = d.statusLog) (l : List α) (d : Db) :
    (l.foldl f d).statusLog = d.statusLog := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => simp only [List.foldl, ih, hf]

/-- A fold of steps that each drop the batches of one index drops the batches of every index. -/
theorem foldl_dropBatches (f : Db → Nat → Db)
    (hf : ∀ d i, (f d i).batchTransfers = d.batchTransfers.filter (·.idx != i))
    (l : List Nat) (d : Db) :
    (l.foldl f d).batchTransfers = d.batchTransfers.filter (fun b => !l.contains b.idx) := by
  induction l generalizing d with
  | nil => exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons a l ih =>
    simp only [List.foldl, ih, hf, List.filter_filter]
    congr 1
    funext b
    by_cases h : b.idx = a <;> simp [h]

/-- `delete_transfers` changes no status: the log stays. -/
theorem Wallet.deleteTransfers_log (w w' : Wallet) (now : Nat) (bi : Option Nat)
    (noAssetOnly changed : Bool) (h : w.deleteTransfers now bi noAssetOnly = .ok (w', changed)) :
    w'.db.statusLog = w.db.statusLog := by
  unfold Wallet.deleteTransfers at h
  cases bi with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    split <;> simp only [Wallet.updateBackupInfo] <;> apply foldl_statusLog <;> intros <;> rfl
  | some i =>
    simp only at h
    split at h
    · split at h
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        split <;> simp only [Wallet.updateBackupInfo] <;> apply foldl_statusLog <;> intros <;> rfl
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h


/-- A batch a fold of drops removes has an index of the fold. -/
theorem dropped_target (f : Db → Nat → Db)
    (hf : ∀ d i, (f d i).batchTransfers = d.batchTransfers.filter (·.idx != i))
    (l : List Nat) (d : Db) (b : DbBatchTransfer) (hb : b ∈ d.batchTransfers)
    (hgone : b ∉ (l.foldl f d).batchTransfers) : b.idx ∈ l := by
  rw [foldl_dropBatches f hf] at hgone
  by_cases hc : b.idx ∈ l
  · exact hc
  · exact absurd (List.mem_filter.mpr ⟨hb, by simpa using hc⟩) hgone

/-- `delete_transfers` deletes failed batches only, batch indices being unique (`Db.keysOk`): a
batch it removes shares its index with a failed one. -/
theorem Wallet.deleteTransfers_failed (w w' : Wallet) (now : Nat) (bi : Option Nat)
    (noAssetOnly changed : Bool) (h : w.deleteTransfers now bi noAssetOnly = .ok (w', changed))
    (b : DbBatchTransfer) (hb : b ∈ w.db.batchTransfers) (hgone : b ∉ w'.db.batchTransfers) :
    ∃ b' ∈ w.db.batchTransfers, b'.idx = b.idx ∧ b'.status = .failed := by
  unfold Wallet.deleteTransfers at h
  cases bi with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hin := by
      split at hgone <;> simp only [Wallet.updateBackupInfo] at hgone <;>
        exact dropped_target _ (fun _ _ => rfl) _ _ b hb hgone
    simp only [List.mem_map, List.mem_filter] at hin
    obtain ⟨b', ⟨hb', hp⟩, hi⟩ := hin
    refine ⟨b', hb', hi, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact hp.1.1
  | some i =>
    simp only at h
    split at h
    · rename_i b0 hb0
      split at h
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hc
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have hin := by
          split at hgone <;> simp only [Wallet.updateBackupInfo] at hgone <;>
            exact dropped_target _ (fun _ _ => rfl) _ _ b hb hgone
        simp only [List.mem_singleton] at hin
        have hm := List.mem_of_find?_eq_some hb0
        have hi := List.find?_some hb0
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true] at hc
        refine ⟨b0, hm, by simpa [hin] using hi, ?_⟩
        exact Classical.not_not.mp hc.1.1
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Setting a batch's status leaves the other batches as they were. -/
theorem Db.setBatchStatus_batch_ne (d : Db) (i c : Nat) (st : TransferStatus) (now : Nat)
    (h : c ≠ i) : (d.setBatchStatus i st now).batch? c = d.batch? c := by
  simp only [Db.setBatchStatus, Db.updateBatch, Db.batch?, List.find?_map]
  have hp : ((fun b : DbBatchTransfer => b.idx == c) ∘ fun b =>
      if b.idx == i then { b with status := st, updatedAt := now } else b) =
      fun b => b.idx == c := by
    funext b; by_cases hb : b.idx = i <;> simp [hb]
  rw [hp]
  cases hf : d.batchTransfers.find? (·.idx == c) with
  | none => rfl
  | some b =>
    have hc : b.idx = c := by simpa using List.find?_some hf
    have : b.idx ≠ i := hc ▸ h
    simp [this]

/-- Failing a batch keeps every reservation for one pending operation: it releases the failed
batch's own, and the other batches keep their status. -/
theorem Wallet.failBatch_reservationsOk (w : Wallet) (now bi : Nat) (h : w.db.reservationsOk) :
    (w.failBatch now bi).db.reservationsOk := by
  simp only [Db.reservationsOk, List.all_eq_true] at h ⊢
  intro r hr
  simp only [Wallet.failBatch, List.mem_filter] at hr
  obtain ⟨hr, hne⟩ := hr
  have := h r (by simpa [Db.setBatchStatus, Db.updateBatch] using hr)
  revert this hne
  simp only [Wallet.failBatch]
  cases r.forVanilla <;> cases hc : r.forColored <;> simp only [imp_self, implies_true]
  rename_i c
  intro hne hok
  have hci : c ≠ bi := fun e => by simp [e] at hne
  change Option.any _ ((w.db.setBatchStatus bi .failed now).batch? c) = true
  rw [Db.setBatchStatus_batch_ne _ _ _ _ _ hci]
  exact hok

/-- Dropping the batches of one index leaves the batch of another index as it was. -/
theorem find?_drop_ne (l : List DbBatchTransfer) (i c : Nat) (h : c ≠ i) :
    (l.filter (·.idx != i)).find? (·.idx == c) = l.find? (·.idx == c) := by
  rw [List.find?_filter]
  congr 1
  funext b
  by_cases hb : b.idx = c
  · simp [hb, h]
  · simp [hb]

/-- The backup time is no part of the reservation rule. -/
theorem Db.reservationsOk_backupInfo (d : Db) (i : DbBackupInfo) :
    ({ d with backupInfo := i } : Db).reservationsOk = d.reservationsOk := rfl

/-- A fold of steps that each drop a batch with its reservations keeps the reservation rule. -/
theorem foldl_reservationsOk (f : Db → Nat → Db)
    (hb : ∀ d i, (f d i).batchTransfers = d.batchTransfers.filter (·.idx != i))
    (hr : ∀ d i, (f d i).reserved = d.reserved.filter (·.forColored != some i))
    (l : List Nat) (d : Db) (h : d.reservationsOk) : (l.foldl f d).reservationsOk := by
  induction l generalizing d with
  | nil => exact h
  | cons a l ih =>
    apply ih
    simp only [Db.reservationsOk, List.all_eq_true, hr, List.mem_filter] at h ⊢
    intro r ⟨hm, hne⟩
    have := h r hm
    revert this hne
    cases r.forVanilla <;> cases hc : r.forColored <;> simp only [imp_self, implies_true]
    rename_i c
    intro hne hok
    have hca : c ≠ a := fun e => by simp [e] at hne
    simp only [Db.batch?, hb, find?_drop_ne _ _ _ hca]
    exact hok

/-- `delete_transfers` keeps every reservation for one pending operation. -/
theorem Wallet.deleteTransfers_reservationsOk (w w' : Wallet) (now : Nat) (bi : Option Nat)
    (noAssetOnly changed : Bool) (h : w.deleteTransfers now bi noAssetOnly = .ok (w', changed))
    (hw : w.db.reservationsOk) : w'.db.reservationsOk := by
  unfold Wallet.deleteTransfers at h
  cases bi with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    split <;> simp only [Wallet.updateBackupInfo, Db.reservationsOk_backupInfo] <;>
      apply foldl_reservationsOk <;> first | exact hw | (intros; rfl)
  | some i =>
    simp only at h
    split at h
    · split at h
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        split <;> simp only [Wallet.updateBackupInfo, Db.reservationsOk_backupInfo] <;>
          apply foldl_reservationsOk <;> first | exact hw | (intros; rfl)
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- An end moving the batch its begin saved logs an edge: from begun or waiting for the
counterparty to waiting for the counterparty or for confirmations. `hb'` holds when batch indices
are unique. -/
theorem Wallet.updateOrSaveTransfers_edges (w : Wallet) (op : PendingOp) (st : TransferStatus)
    (hashes : List (String × String)) (now : Nat) (syncUsed : Bool) (b : DbBatchTransfer)
    (hb : w.db.batchByTxid? op.txid false = some b) (hb' : w.db.batch? b.idx = some b)
    (hs : b.status = .initiated ∨ b.status = .waitingCounterparty)
    (hst : st = .waitingCounterparty ∨ st = .waitingConfirmations) :
    w.db.logGrowsByEdges (w.updateOrSaveTransfers op st hashes now syncUsed).db := by
  have hin : b.incoming = false := by
    have := List.find?_some hb
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  obtain ⟨n, e, k⟩ := w.db.setBatchStatus_edges b.idx st now (by
    intro b' h' _
    rw [hb'] at h'
    cases h'
    rw [hin]
    rcases hs with hs | hs <;> rcases hst with hst | hst <;> rw [hs, hst] <;> decide)
  refine ⟨n, ?_, k⟩
  rw [← e]
  unfold Wallet.updateOrSaveTransfers
  rw [hb]
  simp only
  split
  · rw [foldl_statusLog, foldl_statusLog]
    all_goals intro d a; split <;> first | rfl |
      (apply foldl_statusLog; intro d t; first | rfl | (split <;> rfl))
  · rw [foldl_statusLog]
    intro d a; split <;> first | rfl | (apply foldl_statusLog; intro d t; split <;> rfl)
end Rgb.Lib
