module

public import B0198.RamifiedCharacters.Core.ConditionExpansion

public section

namespace B0198.Moment

theorem prod_sign_eq {κ : Type} (s : Finset κ) (x : κ → ZMod 2) :
    ∏ i ∈ s, (if x i = 0 then (1 : ℝ) else -1) = if ∑ i ∈ s, x i = 0 then 1 else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sign_add]

theorem sign_le_one (x : ZMod 2) : (if x = 0 then (1 : ℝ) else -1) ≤ 1 := by
  split_ifs <;> norm_num

open scoped Classical in
theorem card_conditions_le_matching {κ α : Type} [Fintype κ] (A : Finset α) {V : κ → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)] [∀ i, Fintype (V i →+ ZMod 2)]
    (H : ∀ i, AddSubgroup (V i)) (f : ∀ i, α → V i) (Λ : α → Set (∀ i, V i →+ ZMod 2)) :
    ((A.filter fun m => ∀ i, f i m ∈ H i).card : ℝ) *
        ∏ i, ((Finset.univ.filter fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0).card : ℝ) ≤
      ∑ m ∈ A, (((Fintype.piFinset fun i => Finset.univ.filter
          fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0).filter fun l => l ∈ Λ m).card : ℝ) +
      ∑ m ∈ A, ∑ l ∈ (Fintype.piFinset fun i => Finset.univ.filter
          fun l : V i →+ ZMod 2 => ∀ h ∈ H i, l h = 0).filter (fun l => l ∉ Λ m),
        (if ∑ i, l i (f i m) = 0 then (1 : ℝ) else -1) := by
  have h := card_conditions_mul_prod Finset.univ A H f
  simp only [Finset.mem_univ, true_implies] at h
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.prod_univ_sum]
  simp only [prod_sign_eq]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l => l ∈ Λ m)]
  refine add_le_add ?_ le_rfl
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun l _ => sign_le_one _

end B0198.Moment
