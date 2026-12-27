module

public import B0070.Gaussian.Density
public import B0172.Gaussian.Projection

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

export B0070 (gaussianDensity gaussianDensity_pos continuous_gaussianDensity
  integral_exp_neg_mul_sq_norm_add integrable_exp_neg_mul_sq_norm_add sqrt_two_pi_pow
  integral_gaussianDensity integrable_gaussianDensity stdGaussian_eq_withDensity)

theorem stdGaussian_ne_zero_of_isOpen {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hne : U.Nonempty) : stdGaussian (EuclideanSpace ℝ (Fin n)) U ≠ 0 := by
  rw [stdGaussian_eq_withDensity, Ne, withDensity_apply_eq_zero'
    (continuous_gaussianDensity.measurable.ennreal_ofReal.aemeasurable)]
  have h : {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal (gaussianDensity n x) ≠ 0} = univ :=
    eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.2 (gaussianDensity_pos x)).ne'
  rw [h, univ_inter]
  exact hU.measure_ne_zero volume hne

end B0172
