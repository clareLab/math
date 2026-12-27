module

public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem integral_max_inner_zero_of_norm_eq_one {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∫ x, max ⟪e, x⟫ 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = phi 0 := by
  have h := integral_comp_inner e (ψ := fun t ↦ max t 0) (by fun_prop)
  rw [h, he, integral_gaussianReal_eq]
  have h2 := integral_posPart_mul_phi 0
  simp only [sub_zero, zero_mul] at h2
  rw [← h2]
  congr 1
  ext t
  simp only [one_mul, smul_eq_mul]
  ring

theorem norm_moment_le_phi_zero {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    ‖moment A‖ ≤ phi 0 := by
  rcases eq_or_ne (moment A) 0 with h | h
  · rw [h, norm_zero]
    exact phi_nonneg _
  set e := ‖moment A‖⁻¹ • moment A with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have h1 : ⟪e, moment A⟫ = ‖moment A‖ := by
    rw [he_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h2 : ∫ x in A, ⟪e, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x, max ⟪e, x⟫ 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_indicator hA]
    refine integral_mono ((integrable_inner_stdGaussian e).indicator hA)
      (integrable_inner_stdGaussian e).pos_part fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      exact le_max_left _ _
    · simp only [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [← inner_moment, h1, integral_max_inner_zero_of_norm_eq_one he] at h2
  exact h2

theorem phi_zero_sq : phi 0 ^ 2 = 1 / (2 * π) := by
  rw [phi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one, inv_pow]
  rw [sq_sqrt (by positivity), one_div]

theorem sq_norm_moment_le {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) {C : ℝ}
    (hC : 9 / (8 * π) ≤ C) : ‖moment A‖ ^ 2 ≤ 4 / 9 * C := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_moment_le_phi_zero hA) 2
  rw [phi_zero_sq] at h1
  have h2 : 1 / (2 * π) = 4 / 9 * (9 / (8 * π)) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4 / 9)]

end B0172
