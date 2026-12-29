module

public import B0180.Commuting.PointEval
public import B0180.Algorithm.VectorTable
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ}

theorem Triple.cond_lt {P R : State → Prop} {X Y : Term} {a b : Command} {x y : ℤ} {T : ℕ}
    (hX : ∀ σ, P σ → X.val Q base σ = x) (hY : ∀ σ, P σ → Y.val Q base σ = y)
    (h₁ : x < y → Triple Q base a P R T) (h₂ : ¬ x < y → Triple Q base b P R T) :
    Triple Q base (.cond (.lt X Y) a b) P R ((Term.lt X Y).toExpression.length + 2 + T) := by
  refine (Triple.cond (T₁ := T) (T₂ := T) (fun σ h => ?_) (fun σ h => ?_)).mono (fun _ h => h)
    (fun _ h => h) (by rw [max_self])
  · have hv := h.2
    rw [Term.val_lt, hX σ h.1, hY σ h.1] at hv
    exact h₁ (lt_of_ite_ne hv) σ h.1
  · have hv := h.2
    rw [Term.val_lt, hX σ h.1, hY σ h.1] at hv
    exact h₂ (not_lt_of_ite_eq hv) σ h.1

theorem Triple.skip_of {P R : State → Prop} {T : ℕ} (h : ∀ σ, P σ → R σ) :
    Triple Q base .skip P R T :=
  Triple.skip.mono (fun _ h => h) h (Nat.zero_le _)

theorem slot_update {a : ℕ} {w : Fin d → ℤ} {σ : State} (h : Slot d a w σ) (q : Fin d) (c : ℤ) :
    Slot d a (Function.update w q c) (σ.write (a + 2) q.1 c) := by
  intro t
  rw [State.write_arrays]
  by_cases ht : t = q
  · subst ht
    rw [ite_eq_left ⟨rfl, rfl⟩, Function.update_self]
  · rw [ite_eq_right (fun h' => ht (Fin.ext h'.2)), Function.update_of_ne ht]
    exact h t

theorem val_get_slot {a k : ℕ} {w : Fin d → ℤ} {σ : State} (h : Slot d a w σ) {q : Fin d}
    (hk : σ.arrays 1 k = q.1) (hq : d < Q) : (Term.get a (.var k)).val Q base σ = w q :=
  (Term.val_get_nat a (Term.val_var_nat hk) (q.2.trans hq)).trans (h q)

section Insert

variable {Fr : Finset (Fin d)} {K : Finset (Fin d × ℤ)} {lo hi z : Fin d → ℤ}

theorem cellLower_insert_eq {q : Fin d} {c : ℤ} (hq : q ∈ Fr) (h1 : lo q < c) (h2 : c ≤ hi q)
    (h3 : c ≤ z q) :
    cellLower Fr (insert (q, c) K) lo hi z =
      Function.update (cellLower Fr K lo hi z) q (max (cellLower Fr K lo hi z q) c) := by
  funext t
  rw [cellLower_insert]
  by_cases ht : t = q
  · subst ht
    rw [ite_eq_left ⟨rfl, hq, h1, h2, h3⟩, Function.update_self]
  · rw [ite_eq_right (fun h => ht h.1.symm), Function.update_of_ne ht]

theorem cellLower_insert_of_lt {q : Fin d} {c : ℤ} (h : z q < c) :
    cellLower Fr (insert (q, c) K) lo hi z = cellLower Fr K lo hi z := by
  funext t
  rw [cellLower_insert, ite_eq_right]
  rintro ⟨rfl, -, -, -, h'⟩
  exact absurd h' (not_le.2 h)

theorem cellLower_insert_of_not {q : Fin d} {c : ℤ} (h : ¬ (lo q < c ∧ c ≤ hi q)) :
    cellLower Fr (insert (q, c) K) lo hi z = cellLower Fr K lo hi z := by
  funext t
  rw [cellLower_insert, ite_eq_right]
  rintro ⟨rfl, -, h1, h2, -⟩
  exact h ⟨h1, h2⟩

theorem upperCut_insert_eq {q : Fin d} {c : ℤ} (hq : q ∈ Fr) (h1 : lo q < c) (h2 : c ≤ hi q)
    (h3 : z q < c) :
    upperCut Fr (insert (q, c) K) lo hi z =
      Function.update (upperCut Fr K lo hi z) q (min (upperCut Fr K lo hi z q) c) := by
  funext t
  rw [upperCut_insert]
  by_cases ht : t = q
  · subst ht
    rw [ite_eq_left ⟨rfl, hq, h1, h2, h3⟩, Function.update_self]
  · rw [ite_eq_right (fun h => ht h.1.symm), Function.update_of_ne ht]

theorem upperCut_insert_of_le {q : Fin d} {c : ℤ} (h : c ≤ z q) :
    upperCut Fr (insert (q, c) K) lo hi z = upperCut Fr K lo hi z := by
  funext t
  rw [upperCut_insert, ite_eq_right]
  rintro ⟨rfl, -, -, -, h'⟩
  exact absurd h (not_le.2 h')

theorem upperCut_insert_of_not {q : Fin d} {c : ℤ} (h : ¬ (lo q < c ∧ c ≤ hi q)) :
    upperCut Fr (insert (q, c) K) lo hi z = upperCut Fr K lo hi z := by
  funext t
  rw [upperCut_insert, ite_eq_right]
  rintro ⟨rfl, -, h1, h2, -⟩
  exact h ⟨h1, h2⟩

end Insert

def cutUpdate : Command :=
  .cond (.lt (.get 42 (.var 134)) (.var 135))
    (.cond (.lt (.get 43 (.var 134)) (.var 135)) .skip
      (.cond (.lt (.get 9 (.var 134)) (.var 135))
        (.cond (.lt (.var 135) (.get 45 (.var 134))) (.put 45 (.var 134) (.var 135)) .skip)
        (.cond (.lt (.get 44 (.var 134)) (.var 135)) (.put 44 (.var 134) (.var 135)) .skip)))
    .skip

structure CellInput (G : State → Prop) (lo hi z : Fin d → ℤ) (Q base : ℕ) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  lo : ∀ σ, G σ → Slot d 42 lo σ
  hi : ∀ σ, G σ → Slot d 43 hi σ
  point : ∀ σ, G σ → Slot d 9 z σ
  vars : ∀ k, k = 70 ∨ 133 ≤ k ∧ k ≤ 135 → VarStable G k
  arrays : ∀ a, a = 44 ∨ a = 45 → ArrayStable G a

def CellState (G : State → Prop) (Fr : Finset (Fin d)) (K : Finset (Fin d × ℤ))
    (lo hi z : Fin d → ℤ) (σ : State) : Prop :=
  (G σ ∧ Slot d 44 (cellLower Fr K lo hi z) σ) ∧ Slot d 45 (upperCut Fr K lo hi z) σ

variable {G : State → Prop} {lo hi z : Fin d → ℤ} {Fr : Finset (Fin d)}

theorem triple_cutUpdate (hg : CellInput G lo hi z Q base) (hdQ : d < Q)
    (K : Finset (Fin d × ℤ)) (q : Fin d) (c : ℤ) (hq : q ∈ Fr) :
    Triple Q base cutUpdate
      (fun σ => (CellState G Fr K lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧ σ.arrays 1 135 = c)
      (fun σ => (CellState G Fr (insert (q, c) K) lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧
        σ.arrays 1 135 = c) 400 := by
  let P := fun σ => (CellState G Fr K lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧ σ.arrays 1 135 = c
  have hc : ∀ σ, P σ → (Term.var 135).val Q base σ = c := fun σ h => h.2
  have get : ∀ {a : ℕ} {w : Fin d → ℤ}, (∀ σ, P σ → Slot d a w σ) →
      ∀ σ, P σ → (Term.get a (.var 134)).val Q base σ = w q :=
    fun hs σ h => val_get_slot (hs σ h) h.1.2 hdQ
  have s42 : ∀ σ, P σ → Slot d 42 lo σ := fun σ h => hg.lo σ h.1.1.1.1
  have s43 : ∀ σ, P σ → Slot d 43 hi σ := fun σ h => hg.hi σ h.1.1.1.1
  have s9 : ∀ σ, P σ → Slot d 9 z σ := fun σ h => hg.point σ h.1.1.1.1
  have s44 : ∀ σ, P σ → Slot d 44 (cellLower Fr K lo hi z) σ := fun σ h => h.1.1.1.2
  have s45 : ∀ σ, P σ → Slot d 45 (upperCut Fr K lo hi z) σ := fun σ h => h.1.1.2
  have keep : ∀ σ, P σ → cellLower Fr (insert (q, c) K) lo hi z = cellLower Fr K lo hi z →
      upperCut Fr (insert (q, c) K) lo hi z = upperCut Fr K lo hi z →
      (CellState G Fr (insert (q, c) K) lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧
        σ.arrays 1 135 = c := by
    intro σ h e1 e2
    unfold CellState
    rw [e1, e2]
    exact h
  have put44 : ∀ σ, P σ → cellLower Fr (insert (q, c) K) lo hi z =
      Function.update (cellLower Fr K lo hi z) q c →
      upperCut Fr (insert (q, c) K) lo hi z = upperCut Fr K lo hi z →
      (CellState G Fr (insert (q, c) K) lo hi z (σ.write (44 + 2) q.1 c) ∧
        (σ.write (44 + 2) q.1 c).arrays 1 134 = q.1) ∧
        (σ.write (44 + 2) q.1 c).arrays 1 135 = c := by
    intro σ h e1 e2
    unfold CellState
    rw [e1, e2]
    exact ⟨⟨⟨⟨hg.arrays 44 (Or.inl rfl) σ _ _ h.1.1.1.1, slot_update h.1.1.1.2 q c⟩,
      arrayStable_slot (by decide) _ σ _ _ h.1.1.2⟩, arrayStable_var _ _ 44 σ _ _ h.1.2⟩,
      arrayStable_var _ _ 44 σ _ _ h.2⟩
  have put45 : ∀ σ, P σ → cellLower Fr (insert (q, c) K) lo hi z = cellLower Fr K lo hi z →
      upperCut Fr (insert (q, c) K) lo hi z = Function.update (upperCut Fr K lo hi z) q c →
      (CellState G Fr (insert (q, c) K) lo hi z (σ.write (45 + 2) q.1 c) ∧
        (σ.write (45 + 2) q.1 c).arrays 1 134 = q.1) ∧
        (σ.write (45 + 2) q.1 c).arrays 1 135 = c := by
    intro σ h e1 e2
    unfold CellState
    rw [e1, e2]
    exact ⟨⟨⟨⟨hg.arrays 45 (Or.inr rfl) σ _ _ h.1.1.1.1,
      arrayStable_slot (by decide) _ σ _ _ h.1.1.1.2⟩, slot_update h.1.1.2 q c⟩,
      arrayStable_var _ _ 45 σ _ _ h.1.2⟩, arrayStable_var _ _ 45 σ _ _ h.2⟩
  have putv : ∀ σ, P σ → ((Term.var 134).val Q base σ % Q).toNat = q.1 := by
    intro σ h
    rw [Term.val_var, h.1.2]
    exact emod_nat (q.2.trans hdQ)
  refine (Triple.cond_lt (T := 230) (get s42) hc (fun h1 => ?_) (fun h1 => ?_)).mono
    (fun _ h => h) (fun _ h => h) (by decide)
  · refine (Triple.cond_lt (T := 160) (get s43) hc (fun h2 => ?_) (fun h2 => ?_)).mono
      (fun _ h => h) (fun _ h => h) (by decide)
    · exact Triple.skip_of fun σ h => keep σ h (cellLower_insert_of_not (by omega))
        (upperCut_insert_of_not (by omega))
    · refine (Triple.cond_lt (T := 100) (get s9) hc (fun h3 => ?_) (fun h3 => ?_)).mono
        (fun _ h => h) (fun _ h => h) (by decide)
      · refine (Triple.cond_lt (T := 30) hc (get s45) (fun h4 => ?_) (fun h4 => ?_)).mono
          (fun _ h => h) (fun _ h => h) (by decide)
        · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
          rw [putv σ h, hc σ h]
          exact put45 σ h (cellLower_insert_of_lt h3) (by
            rw [upperCut_insert_eq hq h1 (not_lt.1 h2) h3, min_eq_right h4.le])
        · exact Triple.skip_of fun σ h => keep σ h (cellLower_insert_of_lt h3) (by
            rw [upperCut_insert_eq hq h1 (not_lt.1 h2) h3, min_eq_left (not_lt.1 h4),
              Function.update_eq_self])
      · refine (Triple.cond_lt (T := 30) (get s44) hc (fun h4 => ?_) (fun h4 => ?_)).mono
          (fun _ h => h) (fun _ h => h) (by decide)
        · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h) (by decide)
          rw [putv σ h, hc σ h]
          exact put44 σ h (by
            rw [cellLower_insert_eq hq h1 (not_lt.1 h2) (not_lt.1 h3), max_eq_right h4.le])
            (upperCut_insert_of_le (not_lt.1 h3))
        · exact Triple.skip_of fun σ h => keep σ h (by
            rw [cellLower_insert_eq hq h1 (not_lt.1 h2) (not_lt.1 h3), max_eq_left (not_lt.1 h4),
              Function.update_eq_self]) (upperCut_insert_of_le (not_lt.1 h3))
  · exact Triple.skip_of fun σ h => keep σ h (cellLower_insert_of_not (by omega))
      (upperCut_insert_of_not (by omega))

def RecordRows (start len : ℕ) (rec : ℕ → Fin d × ℤ × ℤ) (σ : State) : Prop :=
  ∀ u < len, σ.arrays 43 (3 * (start + u)) = (rec u).1.1 ∧
    σ.arrays 43 (3 * (start + u) + 1) = (rec u).2.1 ∧
    σ.arrays 43 (3 * (start + u) + 2) = (rec u).2.2

def recordTerm (k : ℕ) : Term := .get 41 (3 * (.var 141 + .var 133) + .lit k)

def cutRecordStep : Command :=
  .seq (.seq (.assign 134 (recordTerm 0)) (.assign 135 (recordTerm 1)))
    (.seq cutUpdate (.seq (.assign 135 (recordTerm 2)) cutUpdate))

def cellInit : Command :=
  .loop 70 inputDim
    (.seq (.put 44 (.var 70) (.get 42 (.var 70))) (.put 45 (.var 70) (.get 43 (.var 70) + 1)))

def cellScan : Command := .seq cellInit (.loop 133 (.var 142) cutRecordStep)

def recordCuts (rec : ℕ → Fin d × ℤ × ℤ) (m : ℕ) : Finset (Fin d × ℤ) :=
  (range m).biUnion fun u => cutPair (rec u)

theorem recordCuts_zero (rec : ℕ → Fin d × ℤ × ℤ) : recordCuts rec 0 = ∅ := by
  simp [recordCuts]

theorem recordCuts_succ (rec : ℕ → Fin d × ℤ × ℤ) (m : ℕ) :
    recordCuts rec (m + 1) =
      insert ((rec m).1, (rec m).2.2) (insert ((rec m).1, (rec m).2.1) (recordCuts rec m)) := by
  ext κ
  rw [recordCuts, recordCuts, range_add_one, biUnion_insert]
  simp only [cutPair, mem_union, mem_insert,
    mem_singleton]
  tauto

structure RecordInput (G : State → Prop) (start len : ℕ) (rec : ℕ → Fin d × ℤ × ℤ)
    (Fr : Finset (Fin d)) (Q : ℕ) : Prop where
  first : ∀ σ, G σ → σ.arrays 1 141 = start
  count : ∀ σ, G σ → σ.arrays 1 142 = len
  rows : ∀ σ, G σ → RecordRows start len rec σ
  free : ∀ u < len, (rec u).1 ∈ Fr
  address : 3 * (start + len) + 3 ≤ Q

theorem val_recordTerm {σ : State} {start u k : ℕ} (h141 : σ.arrays 1 141 = start)
    (h133 : σ.arrays 1 133 = u) (hk : k ≤ 2) (hQ : 3 * (start + u) + 3 ≤ Q) :
    (recordTerm k).val Q base σ = σ.arrays 43 (3 * (start + u) + k) := by
  have hs := Term.val_add_nat (Q := Q) (base := base) (Term.val_var_nat h141)
    (Term.val_var_nat h133) (by omega)
  have hm := Term.val_mul_nat (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 3) hs (by omega)
  have ha := Term.val_add_nat hm (Term.val_lit (Q := Q) (base := base) (σ := σ) (k : ℤ))
    (by omega)
  exact Term.val_get_nat 41 ha (by omega)

theorem triple_cellScan (hg : CellInput G lo hi z Q base) (hdQ : d < Q)
    (hhi : ∀ t, |hi t + 1| ≤ Q) {start len : ℕ} {rec : ℕ → Fin d × ℤ × ℤ}
    (hr : RecordInput G start len rec Fr Q) :
    Triple Q base cellScan G (CellState G Fr (recordCuts rec len) lo hi z)
      (200 + d * 200 + len * 1500) := by
  have init : Triple Q base cellInit G (CellState G Fr (recordCuts rec 0) lo hi z)
      (50 + d * 170) := by
    rw [recordCuts_zero]
    refine (Triple.loop (N := d) (T := 120) (I := fun m σ => G σ ∧
        (∀ t : Fin d, t.1 < m → σ.arrays 46 t.1 = lo t) ∧
          ∀ t : Fin d, t.1 < m → σ.arrays 47 t.1 = hi t + 1)
      (fun σ h => by rw [hg.dim σ h, Int.toNat_natCast])
      (fun σ h => ⟨h, fun _ h' => absurd h' (Nat.not_lt_zero _),
        fun _ h' => absurd h' (Nat.not_lt_zero _)⟩) fun m hm => ?_).mono
      (fun _ h => h) (fun σ h => ⟨⟨h.1, fun t => ?_⟩, fun t => ?_⟩) ?_
    · refine (Triple.seq (S := fun σ => ∃ τ, (G τ ∧ (∀ t : Fin d, t.1 < m →
          τ.arrays 46 t.1 = lo t) ∧ ∀ t : Fin d, t.1 < m → τ.arrays 47 t.1 = hi t + 1) ∧
          σ = (τ.write 1 70 m).write 46 m (lo ⟨m, hm⟩)) (Triple.put fun σ h => ?_)
        (Triple.put fun σ h => ?_)).mono (fun _ h => h) (fun _ h => h) (by decide)
      · obtain ⟨τ, hτ, rfl⟩ := h
        refine ⟨τ, hτ, ?_⟩
        have e : (τ.write 1 70 m).arrays 1 70 = m := write_var_self _ _ _
        have g := hg.lo _ (hg.vars 70 (Or.inl rfl) τ (m : ℤ) hτ.1)
        rw [Term.val_var, e, emod_nat (hm.trans hdQ)]
        rw [val_get_slot (q := ⟨m, hm⟩) g e hdQ]
      · obtain ⟨τ, ⟨hG, h46, h47⟩, rfl⟩ := h
        have hG' := hg.vars 70 (Or.inl rfl) τ (m : ℤ) hG
        have e : ((τ.write 1 70 m).write 46 m (lo ⟨m, hm⟩)).arrays 1 70 = m := by
          rw [State.write_arrays, ite_eq_right (by omega)]
          exact write_var_self _ _ _
        have g : Slot d 43 hi ((τ.write 1 70 m).write 46 m (lo ⟨m, hm⟩)) :=
          arrayStable_slot (by decide) _ _ _ _ (hg.hi _ hG')
        have v := val_get_slot (Q := Q) (base := base) (q := ⟨m, hm⟩) g e hdQ
        rw [Term.val_var, e, emod_nat (hm.trans hdQ), Term.val_add, v, Term.val_ofNat,
          Nat.cast_one, wrap_of_abs_le (hhi _)]
        refine ⟨hg.arrays 45 (Or.inr rfl) _ _ _ (hg.arrays 44 (Or.inl rfl) _ _ _ hG'),
          fun t ht => ?_, fun t ht => ?_⟩
        · rw [State.write_arrays, ite_eq_right (by omega), State.write_arrays]
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
          · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega)]
            exact h46 t h
          · rw [ite_eq_left ⟨rfl, h⟩, show t = ⟨m, hm⟩ from Fin.ext h]
        · rw [State.write_arrays]
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
          · rw [ite_eq_right (by omega), State.write_arrays, ite_eq_right (by omega),
              State.write_arrays, ite_eq_right (by omega)]
            exact h47 t h
          · rw [ite_eq_left ⟨rfl, h⟩, show t = ⟨m, hm⟩ from Fin.ext h]
    · rw [cellLower_empty]
      exact h.2.1 t t.2
    · rw [upperCut_empty]
      exact h.2.2 t t.2
    · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega
  have cs : ∀ K : Finset (Fin d × ℤ), ∀ k, k = 70 ∨ 133 ≤ k ∧ k ≤ 135 →
      VarStable (CellState G Fr K lo hi z) k := fun K k hk σ v h =>
    ⟨⟨hg.vars k hk σ v h.1.1, varStable_slot _ _ _ σ v h.1.2⟩, varStable_slot _ _ _ σ v h.2⟩
  let I := fun m σ => CellState G Fr (recordCuts rec m) lo hi z σ
  have step : ∀ m < len, Triple Q base cutRecordStep (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 133 m)
      (I (m + 1)) 1300 := by
    intro m hm
    let q := (rec m).1
    let K := recordCuts rec m
    let K1 := insert (q, (rec m).2.1) K
    have hq := hr.free m hm
    have addr : 3 * (start + m) + 3 ≤ Q := by have := hr.address; omega
    have rd : ∀ k ≤ 2, ∀ σ, G σ → σ.arrays 1 133 = (m : ℤ) →
        (recordTerm k).val Q base σ = σ.arrays 43 (3 * (start + m) + k) :=
      fun k hk σ h h133 => val_recordTerm (hr.first σ h) h133 hk addr
    have a : Triple Q base (.assign 134 (recordTerm 0))
        (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 133 m)
        (fun σ => (CellState G Fr K lo hi z σ ∧ σ.arrays 1 133 = (m : ℤ)) ∧ σ.arrays 1 134 = q.1)
        ((recordTerm 0).toExpression.length + 7) := by
      refine Triple.assign fun σ h => ?_
      obtain ⟨τ, hτ, rfl⟩ := h
      have h1 := cs K 133 (by omega) τ m hτ
      have e := write_var_self τ 133 m
      rw [rd 0 (by omega) _ h1.1.1 e, Nat.add_zero, ((hr.rows _ h1.1.1) m hm).1]
      exact ⟨⟨cs K 134 (by omega) _ _ h1, (write_var_ne (by decide) _).trans e⟩,
        write_var_self _ _ _⟩
    have b : Triple Q base (.assign 135 (recordTerm 1))
        (fun σ => (CellState G Fr K lo hi z σ ∧ σ.arrays 1 133 = (m : ℤ)) ∧ σ.arrays 1 134 = q.1)
        (fun σ => ((CellState G Fr K lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧
          σ.arrays 1 135 = (rec m).2.1) ∧ σ.arrays 1 133 = (m : ℤ))
        ((recordTerm 1).toExpression.length + 7) := by
      refine Triple.assign fun σ h => ?_
      rw [rd 1 (by omega) _ h.1.1.1.1 h.1.2, ((hr.rows _ h.1.1.1.1) m hm).2.1]
      exact ⟨⟨⟨cs K 135 (by omega) _ _ h.1.1, (write_var_ne (by decide) _).trans h.2⟩,
        write_var_self _ _ _⟩, (write_var_ne (by decide) _).trans h.1.2⟩
    have fr : ∀ σ, σ.arrays 1 133 = (m : ℤ) → (cutUpdate.exec Q base σ).arrays 1 133 = (m : ℤ) :=
      fun σ h => (Command.exec_var_eq cutUpdate 133 (by decide) σ).trans h
    have c := (triple_cutUpdate hg hdQ K q (rec m).2.1 hq).frame
      (F := fun σ => σ.arrays 1 133 = (m : ℤ))
      fr
    have e : Triple Q base (.assign 135 (recordTerm 2))
        (fun σ => ((CellState G Fr K1 lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧
          σ.arrays 1 135 = (rec m).2.1) ∧ σ.arrays 1 133 = (m : ℤ))
        (fun σ => ((CellState G Fr K1 lo hi z σ ∧ σ.arrays 1 134 = q.1) ∧
          σ.arrays 1 135 = (rec m).2.2) ∧ σ.arrays 1 133 = (m : ℤ))
        ((recordTerm 2).toExpression.length + 7) := by
      refine Triple.assign fun σ h => ?_
      rw [rd 2 (by omega) _ h.1.1.1.1.1 h.2, ((hr.rows _ h.1.1.1.1.1) m hm).2.2]
      exact ⟨⟨⟨cs K1 135 (by omega) _ _ h.1.1.1, (write_var_ne (by decide) _).trans h.1.1.2⟩,
        write_var_self _ _ _⟩, (write_var_ne (by decide) _).trans h.2⟩
    have f := (triple_cutUpdate hg hdQ K1 q (rec m).2.2 hq).frame
      (F := fun σ => σ.arrays 1 133 = (m : ℤ)) fr
    refine ((a.seq b).seq (c.seq (e.seq f))).mono (fun _ h => h) (fun σ h => ?_) (by decide)
    show CellState G Fr (recordCuts rec (m + 1)) lo hi z σ
    rw [recordCuts_succ]
    exact h.1.1.1
  have loop := Triple.loop (Q := Q) (base := base) (k := 133) (e := .var 142) (N := len)
    (P := I 0) (I := I) (T := 1300) (b := cutRecordStep)
    (fun σ h => by rw [Term.val_var, hr.count σ h.1.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
