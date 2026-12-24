module

public import B0049.Cone.Positivity

@[expose] public section

namespace B0084

open MeasureTheory Set B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_polyCone_of_ne_univ {N : ℕ} (y : Fin N → E)
    (hne : {x | ∀ j, 0 ≤ ⟪y j, x⟫} ≠ univ) :
    ∃ M, 1 ≤ M ∧ ∃ u : Fin M → E, (∀ j, ‖u j‖ = 1) ∧ polyCone u = {x | ∀ j, 0 ≤ ⟪y j, x⟫} := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall fun x j ↦ by rw [h j, inner_zero_left])
  have hunit : ∀ w : E, w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun w hw ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  refine ⟨N, Nat.one_le_iff_ne_zero.2 fun h ↦ (h ▸ j₀).elim0,
    fun j ↦ if y j = 0 then ‖y j₀‖⁻¹ • y j₀ else ‖y j‖⁻¹ • y j, fun j ↦ ?_, ?_⟩
  · by_cases hj : y j = 0
    · simp only [hj, ↓reduceIte]
      exact hunit _ hj₀
    · simp only [hj, ↓reduceIte]
      exact hunit _ hj
  · ext x
    simp only [polyCone, mem_ofPred_eq]
    constructor
    · intro h j
      by_cases hj : y j = 0
      · rw [hj, inner_zero_left]
      · have h1 := h j
        simp only [hj, ↓reduceIte, real_inner_smul_left] at h1
        exact (mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hj))).1 h1
    · intro h j
      by_cases hj : y j = 0
      · simp only [hj, ↓reduceIte, real_inner_smul_left]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (h j₀)
      · simp only [hj, ↓reduceIte, real_inner_smul_left]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (h j)

theorem exists_minimal_polyCone {K : Set E}
    (hex : ∃ M, 1 ≤ M ∧ ∃ u : Fin M → E, (∀ j, ‖u j‖ = 1) ∧ polyCone u = K) :
    ∃ M, 1 ≤ M ∧ ∃ u : Fin M → E, (∀ j, ‖u j‖ = 1) ∧ polyCone u = K ∧
      ∀ i j, i ≠ j → u i ≠ u j := by
  classical
  obtain ⟨hM, u, hu, hKu⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hM, u, hu, hKu, fun i j hij heq ↦ ?_⟩
  obtain ⟨u', hu'1, hu'2⟩ := exists_polyCone_eq_of_eq u hij heq
  have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have hlt : Nat.find hex - 1 < Nat.find hex := by omega
  refine Nat.find_min hex hlt ⟨by omega, u', fun k ↦ ?_, by rw [hu'2]; exact hKu⟩
  obtain ⟨l, hl⟩ := hu'1 k
  rw [hl]
  exact hu l

end B0084
