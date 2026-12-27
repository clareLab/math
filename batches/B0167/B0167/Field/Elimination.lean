module

public import B0167.Reduction.EliminationExpectation
public import B0167.Entropy.Truncated

@[expose] public section

namespace B0167

open Finset Function Real B0118

noncomputable section

variable {n : ℕ}

def kronReduction (w : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  eliminateList w ((List.finRange n).filter (· ∉ B))

theorem mem_filter_finRange_iff (B : Finset (Fin n)) (x : Fin n) :
    x ∈ (List.finRange n).filter (· ∉ B) ↔ x ∉ B := by
  simp [List.mem_filter, List.mem_finRange]

theorem isWeight_kronReduction {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (B : Finset (Fin n)) : IsWeight (kronReduction w B) :=
  isWeight_eliminateList hw _

theorem kronReduction_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {B : Finset (Fin n)} {i j : Fin n} (h : ¬ (i ∈ B ∧ j ∈ B)) :
    kronReduction w B i j = 0 := by
  apply eliminateList_eq_zero_of_mem hw
  rw [mem_filter_finRange_iff, mem_filter_finRange_iff]
  by_contra hc
  exact h ⟨not_not.1 fun hi => hc (Or.inl hi), not_not.1 fun hj => hc (Or.inr hj)⟩

theorem kronReduction_le_of_subset {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {B B' : Finset (Fin n)} (h : B ⊆ B') {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) :
    kronReduction w B' i j ≤ kronReduction w B i j := by
  apply eliminateList_le_of_subset hw
  · intro x hx
    rw [mem_filter_finRange_iff] at hx ⊢
    exact fun h' => hx (h h')
  · rw [mem_filter_finRange_iff]
    exact not_not.2 hi
  · rw [mem_filter_finRange_iff]
    exact not_not.2 hj

theorem exists_nonneg_extension_eliminateList {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∃ g : Fin n → ℝ, (∀ i, 0 ≤ g i) ∧ (∀ i, i ∉ l → g i = f i) ∧
      dirichletEnergy (eliminateList w l) f = dirichletEnergy w g := by
  induction l generalizing w with
  | nil => exact ⟨f, hf, fun _ _ => rfl, rfl⟩
  | cons k l ih =>
    obtain ⟨g, hg0, hg, he⟩ := ih (isWeight_vertexElimination hw k)
    refine ⟨update g k ((∑ j, w k j * g j) / ∑ a, w k a), fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik
        rw [update_self]
        exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hw.2.2 _ _) (hg0 j))
          (Finset.sum_nonneg fun a _ => hw.2.2 _ _)
      · rw [update_of_ne hik]
        exact hg0 i
    · have hik : i ≠ k := fun h => hi (h ▸ List.mem_cons_self)
      rw [update_of_ne hik]
      exact hg i fun h => hi (List.mem_cons_of_mem k h)
    · rw [eliminateList, he, dirichletEnergy_vertexElimination hw]

theorem exists_nonneg_extension_kronReduction {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (B : Finset (Fin n)) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∃ g : Fin n → ℝ, (∀ i, 0 ≤ g i) ∧ (∀ i ∈ B, g i = f i) ∧
      dirichletEnergy (kronReduction w B) f = dirichletEnergy w g := by
  obtain ⟨g, hg0, hg, he⟩ := exists_nonneg_extension_eliminateList hw
    ((List.finRange n).filter (· ∉ B)) hf
  refine ⟨g, hg0, fun i hi => hg i ?_, he⟩
  rw [mem_filter_finRange_iff]
  exact not_not.2 hi

theorem truncWeight_le_two_mul {M M' a x : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M')
    (hMM : M' ≤ M ^ 2) : truncWeight M' a x ≤ 2 * truncWeight M a x := by
  unfold truncWeight
  split_ifs with ha
  · have h1 : log M' ≤ 2 * log M := by
      calc log M' ≤ log (M ^ 2) := Real.log_le_log (by linarith) hMM
        _ = 2 * log M := by rw [Real.log_pow]; push_cast; ring
    have hl := Real.log_nonneg hM
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    have h3 := mul_nonneg (sq_nonneg x) hl
    nlinarith [sq_nonneg x]
  · have h := truncLog_le_two_mul (t := x / a) hM hM' hMM
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by ring))

end

end B0167
