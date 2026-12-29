module

public import B0180.Algorithm.SetupConstants

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)} {G : State → Prop}

def flagCell : Term := .var 183 * inputDim + .var 70

def flagTest : Command := .cond (Term.eq (.get 14 (.var 184)) (.var 70)) (.put 48 flagCell 1) .skip

def flagEntry : Command := .seq (.put 48 flagCell 0) (.loop 184 (.var 183) flagTest)

def flagRow : Command := .loop 70 inputDim flagEntry

def flagsCommand : Command := .loop 183 (.var 100 + 1) flagRow

structure FlagInput (Λ : AddSubgroup (Fin d → ℤ)) (R L : ℕ) (Q base : ℕ) (G : State → Prop) :
    Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  pivots : ∀ σ, G σ → PivotTable (cv Λ) (lev Λ R) σ
  top : ∀ σ, G σ → σ.arrays 1 100 = L
  level : L ≤ lev Λ R
  vars : ∀ k, k = 70 ∨ k = 183 ∨ k = 184 → VarStable G k
  flags : ArrayStable G 48

def flagsCost (d : ℕ) := 200 + (d + 1) * (200 + d * (300 + d * 400))

omit [NeZero d] in
theorem val_flagCell {σ : State} {i t : ℕ} (hd : inputDim.val Q base σ = d)
    (h183 : σ.arrays 1 183 = i) (h70 : σ.arrays 1 70 = t) (hQ : i * d + t ≤ Q) :
    flagCell.val Q base σ = ((i * d + t : ℕ) : ℤ) :=
  Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat h183) hd (by omega))
    (Term.val_var_nat h70) hQ

omit [NeZero d] in
theorem flag_index_ne {i i' t t' : ℕ} (ht' : t' < d)
    (h : i' < i ∨ (i' = i ∧ t' ≠ t)) : i' * d + t' ≠ i * d + t := by
  rcases h with h | ⟨rfl, h⟩
  · have : i' * d + d ≤ i * d := by
      have := Nat.mul_le_mul_right d h
      rw [Nat.succ_mul] at this
      exact this
    omega
  · omega

theorem triple_flagsCommand {R L : ℕ} (hf : FlagInput Λ R L Q base G) (hL : (L + 1) * d < Q) :
    Triple Q base flagsCommand G
      (fun σ => G σ ∧ ∀ i ≤ L, PivFlags i (Piv Λ i) σ) (flagsCost d) := by
  have hLd : L ≤ d := hf.level.trans (lev_le_d Λ R)
  have hLR := hf.level
  have hg := hasPivots_cv_lev Λ R
  have hLQ : L + 1 ≤ Q := by
    have := Nat.le_mul_of_pos_right (L + 1) (NeZero.pos d)
    omega
  let I := fun i σ => G σ ∧ ∀ i' < i, PivFlags i' (Piv Λ i') σ
  let J := fun i t σ => (I i σ ∧ σ.arrays 1 183 = i) ∧
    ∀ t' : Fin d, t'.1 < t → σ.arrays 50 (i * d + t'.1) = if t' ∈ Piv Λ i then 1 else 0
  let Kp := fun (i : ℕ) (t : Fin d) m σ => (J i t.1 σ ∧ σ.arrays 1 70 = t.1) ∧
    σ.arrays 50 (i * d + t.1) = if ∃ m' < m, pv (cv Λ) m' = t then 1 else 0
  have wJ : ∀ i t (t0 : Fin d) σ (v : ℤ), i ≤ L → t0.1 = t → J i t σ →
      J i t (σ.write 50 (i * d + t0.1) v) := by
    intro i t t0 σ v hi ht h
    refine ⟨⟨⟨hf.flags σ _ v h.1.1.1, fun i' hi' t' => ?_⟩, ?_⟩, fun t' ht' => ?_⟩
    · rw [State.write_arrays, ite_eq_right (fun h' => flag_index_ne (t := t0.1) t'.2
        (Or.inl hi') h'.2)]
      exact h.1.1.2 i' hi' t'
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.1.2
    · rw [State.write_arrays, ite_eq_right (fun h' => flag_index_ne (t := t0.1) t'.2
        (Or.inr ⟨rfl, by omega⟩) h'.2)]
      exact h.2 t' ht'
  have hcell : ∀ i ≤ L, ∀ t : Fin d, i * d + t.1 < Q := by
    intro i hi t
    have := Nat.mul_le_mul_right d (show i + 1 ≤ L + 1 by omega)
    rw [Nat.succ_mul] at this
    have := t.2
    omega
  have inner : ∀ i ≤ L, ∀ t : Fin d, ∀ m < i, Triple Q base flagTest
      (fun σ => Kp i t m σ ∧ σ.arrays 1 184 = m) (Kp i t (m + 1)) 200 := by
    intro i hi t m hm σ ⟨⟨⟨hJ, h70⟩, hc⟩, h184⟩
    have hmL : m < lev Λ R := by omega
    have hpv : (Term.get 14 (.var 184)).val Q base σ = ((pv (cv Λ) m : Fin d) : ℕ) := by
      rw [Term.val_get_nat 14 (Term.val_var_nat h184) (by omega),
        pv_eq_maxIndex (cv Λ) hg hmL]
      exact hf.pivots _ hJ.1.1.1 m hmL
    have hidx := val_flagCell (hf.dim _ hJ.1.1.1) hJ.1.2 h70 (hcell i hi t).le
    rw [flagTest, Command.exec_cond, Command.cost_cond]
    simp only [Term.val_eq, hpv, Term.val_var, h70]
    by_cases he : pv (cv Λ) m = t
    · have he' : (((pv (cv Λ) m : Fin d) : ℕ) : ℤ) = ((t : ℕ) : ℤ) := by rw [he]
      rw [ite_eq_left he', ite_eq_left one_ne_zero, ite_eq_left one_ne_zero,
        Command.exec_put, hidx, emod_nat (hcell i hi t)]
      refine ⟨⟨⟨wJ i t.1 t σ _ hi rfl hJ, ?_⟩, ?_⟩, ?_⟩
      · rw [State.write_arrays, ite_eq_right (by omega)]
        exact h70
      · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨m, Nat.lt_succ_self m, he⟩]
        rfl
      · simp [Command.cost, flagCell, inputDim, Expression.length]
    · have he' : ¬ (((pv (cv Λ) m : Fin d) : ℕ) : ℤ) = ((t : ℕ) : ℤ) := by
        intro h'
        exact he (Fin.ext (by exact_mod_cast h'))
      rw [ite_eq_right he', ite_eq_right (not_not.2 rfl), ite_eq_right (not_not.2 rfl)]
      refine ⟨⟨⟨hJ, h70⟩, ?_⟩, by simp [Command.cost, Expression.length]⟩
      rw [Command.exec_skip, hc]
      congr 1
      refine propext ⟨fun ⟨m', h1, h2⟩ => ⟨m', by omega, h2⟩, fun ⟨m', h1, h2⟩ => ⟨m', ?_, h2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
      · exact h1
      · subst h1
        exact absurd h2 he
  have entry : ∀ i ≤ L, ∀ t : Fin d, Triple Q base flagEntry
      (fun σ => J i t.1 σ ∧ σ.arrays 1 70 = t.1) (J i (t.1 + 1)) (200 + i * 247) := by
    intro i hi t
    have p0 : Triple Q base (.put 48 flagCell 0)
        (fun σ => J i t.1 σ ∧ σ.arrays 1 70 = t.1) (Kp i t 0) 150 := by
      refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [flagCell, inputDim, Expression.length])
      rw [val_flagCell (hf.dim _ h.1.1.1.1) h.1.1.2 h.2 (hcell i hi t).le,
        emod_nat (hcell i hi t)]
      refine ⟨⟨wJ i t.1 t _ _ hi rfl h.1, ?_⟩, ?_⟩
      · rw [State.write_arrays, ite_eq_right (by omega)]
        exact h.2
      · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
        simp
    have lp := Triple.loop_var (Q := Q) (base := base) (k := 184) (e := .var 183) (N := i)
      (b := flagTest) (T := 200) (P := Kp i t 0) (I := Kp i t)
      (fun σ h => by rw [Term.val_var, h.1.1.1.2, Int.toNat_natCast]) (fun σ h => h)
      (fun m _ σ v h => ⟨⟨⟨⟨⟨hf.vars 184 (by omega) σ v h.1.1.1.1.1, fun i' hi' t' => by
          rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.1.1.1.2 i' hi' t'⟩,
        (write_var_ne (by decide) _).trans h.1.1.1.2⟩, fun t' ht' => by
          rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.1.2 t' ht'⟩,
        (write_var_ne (by decide) _).trans h.1.2⟩, by
          rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
      (inner i hi t)
    refine (p0.seq lp).mono (fun _ h => h) (fun σ h => ?_) (by simp [Expression.length]; omega)
    refine ⟨h.1.1.1, fun t' ht' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | h'
    · exact h.1.1.2 t' h'
    · have e : t' = t := Fin.ext h'
      subst e
      rw [h.2]
      congr 1
      exact propext (mem_Piv Λ).symm
  have row : ∀ i ≤ L, Triple Q base flagRow (fun σ => I i σ ∧ σ.arrays 1 183 = i) (I (i + 1))
      (50 + d * (47 + (200 + d * 247))) := by
    intro i hi
    have lp := Triple.loop_var (Q := Q) (base := base) (k := 70) (e := inputDim) (N := d)
      (b := flagEntry) (T := 200 + i * 247) (P := fun σ => I i σ ∧ σ.arrays 1 183 = i)
      (I := J i) (fun σ h => by rw [hf.dim σ h.1.1, Int.toNat_natCast])
      (fun σ h => ⟨h, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩)
      (fun t _ σ v h => ⟨⟨⟨hf.vars 70 (by omega) σ v h.1.1.1, fun i' hi' t' => by
          rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.1.2 i' hi' t'⟩,
        (write_var_ne (by decide) _).trans h.1.2⟩, fun t' ht' => by
          rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 t' ht'⟩)
      (fun t ht => entry i hi ⟨t, ht⟩)
    refine lp.mono (fun _ h => h) (fun σ h => ⟨h.1.1.1, fun i' hi' => ?_⟩) ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | h'
      · exact h.1.1.2 i' h'
      · subst h'
        exact fun t => h.2 t t.2
    · have := Nat.mul_le_mul_right 247 (show i ≤ d by omega)
      simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      nlinarith
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 183) (e := .var 100 + 1) (N := L + 1)
    (b := flagRow) (T := 50 + d * (47 + (200 + d * 247))) (P := G) (I := I)
    (fun σ h => by rw [Term.val_add_nat (Term.val_var_nat (hf.top σ h)) (Term.val_ofNat 1)
      (by omega), Int.toNat_natCast]) (fun σ h => ⟨h, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩)
    (fun i _ σ v h => ⟨hf.vars 183 (by omega) σ v h.1, fun i' hi' t' => by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 i' hi' t'⟩)
    (fun i hi => row i (by omega))
  refine lp.mono (fun _ h => h) (fun σ h => ⟨h.1, fun i hi => h.2 i (by omega)⟩) ?_
  simp only [flagsCost, Term.toExpression_add, Term.toExpression_var, Term.toExpression_ofNat,
    Expression.length, length_wrapExpression]
  have := Nat.mul_le_mul_right (47 + (50 + d * (47 + (200 + d * 247)))) (show L + 1 ≤ d + 1 by
    omega)
  have h2 : (d + 1) * (47 + (50 + d * (47 + (200 + d * 247)))) ≤
      (d + 1) * (200 + d * (300 + d * 400)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  omega

end B0180.Ram
