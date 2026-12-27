module

public import B0172.Gaussian.OrthogonalDecomposition
public import B0172.Gaussian.SmallBall
public import B0172.Gaussian.DensityIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "γ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))

theorem gaussian_constant_le {θ c : ℝ} (hθ : 0 < θ) (_hc0 : 0 ≤ c) (hc : c ≤ 1 / 8) :
    2 * θ * (2 * π)⁻¹ * exp c * √(π / (1 / 2 - c)) ≤ 3 * θ := by
  have hπ3 := pi_gt_three
  have hπ4 := pi_lt_d2
  have he : exp c ≤ 3 := by
    have h1 := exp_le_exp.2 (show c ≤ 1 by linarith)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hs : √(π / (1 / 2 - c)) ≤ 3 := by
    have h9 : π / (1 / 2 - c) ≤ 9 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc √(π / (1 / 2 - c)) ≤ √9 := Real.sqrt_le_sqrt h9
      _ = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 0 < (2 * π)⁻¹ := by positivity
  calc 2 * θ * (2 * π)⁻¹ * exp c * √(π / (1 / 2 - c)) ≤ 2 * θ * (2 * π)⁻¹ * 3 * 3 := by
        gcongr
    _ = 9 * θ / π := by field_simp; ring
    _ ≤ 3 * θ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

theorem lintegral_strip_le {θ cV cH : ℝ} (hθ : 0 < θ) (hcV : 0 ≤ cV) (hcH : 0 ≤ cH)
    (hc : cV + cH ≤ 1 / 8) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (exp cV * exp (cV * y 0 ^ 2)) *
      {y : EuclideanSpace ℝ (Fin 2) | |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)}.indicator 1 y
        ∂γ₂ ≤ ENNReal.ofReal (3 * θ) := by
  set G : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (exp cV * exp (cV * y 0 ^ 2)) *
    {y : EuclideanSpace ℝ (Fin 2) | |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)}.indicator 1 y
    with hG_def
  have hSm : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) |
      |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hGm : Measurable G :=
    (Continuous.measurable (by fun_prop)).ennreal_ofReal.mul (measurable_one.indicator hSm)
  have hd : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (gaussianDensity 2 y) :=
    continuous_gaussianDensity.measurable.ennreal_ofReal
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hd hGm]
  refine (lintegral_euclideanSpace_two_le _).trans ?_
  set C : ℝ → ℝ := fun s ↦ (2 * π)⁻¹ * exp (-s ^ 2 / 2) * (exp cV * exp (cV * s ^ 2)) with hC
  set r : ℝ → ℝ := fun s ↦ θ * exp cH * exp (cH * s ^ 2) with hr
  have hkey : ∀ s₀ s₁ : ℝ, ((fun y ↦ ENNReal.ofReal (gaussianDensity 2 y)) * G)
      (WithLp.toLp 2 ![s₀, s₁]) ≤ ENNReal.ofReal (C s₀) * (Ioo (-r s₀) (r s₀)).indicator 1 s₁ := by
    intro s₀ s₁
    simp only [Pi.mul_apply, hG_def, Matrix.cons_val_zero]
    by_cases hs : |s₁| < θ * exp cH * exp (cH * s₀ ^ 2)
    · have hs' : s₁ ∈ Ioo (-r s₀) (r s₀) := abs_lt.1 hs
      rw [indicator_of_mem (show (WithLp.toLp 2 ![s₀, s₁] : EuclideanSpace ℝ (Fin 2)) ∈
        {y : EuclideanSpace ℝ (Fin 2) | |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)} from hs),
        indicator_of_mem hs', Pi.one_apply, Pi.one_apply, mul_one, mul_one,
        ← ENNReal.ofReal_mul (gaussianDensity_pos _).le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      unfold gaussianDensity
      have h2 : (√(2 * π)) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
      rw [h2, norm_toLp_two_sq]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      nlinarith [sq_nonneg s₁]
    · rw [indicator_of_notMem (show (WithLp.toLp 2 ![s₀, s₁] : EuclideanSpace ℝ (Fin 2)) ∉
        {y : EuclideanSpace ℝ (Fin 2) | |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)} from hs),
        mul_zero, mul_zero]
      positivity
  have hinner : ∀ s₀ : ℝ, ∫⁻ s₁, ((fun y ↦ ENNReal.ofReal (gaussianDensity 2 y)) * G)
      (WithLp.toLp 2 ![s₀, s₁]) ≤ ENNReal.ofReal (C s₀ * (2 * r s₀)) := by
    intro s₀
    refine (lintegral_mono fun s₁ ↦ hkey s₀ s₁).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioo),
      lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (lintegral_mono hinner).trans ?_
  set c := cV + cH with hc_def
  have hfun : (fun s : ℝ ↦ C s * (2 * r s)) =
      fun s ↦ 2 * θ * (2 * π)⁻¹ * exp c * exp (-(1 / 2 - c) * s ^ 2) := by
    funext s
    have e1 : C s * (2 * r s) = 2 * θ * (2 * π)⁻¹ *
        (exp (-s ^ 2 / 2) * exp cV * exp (cV * s ^ 2) * exp cH * exp (cH * s ^ 2)) := by
      simp only [hC, hr]
      ring
    have e2 : exp (-s ^ 2 / 2) * exp cV * exp (cV * s ^ 2) * exp cH * exp (cH * s ^ 2) =
        exp c * exp (-(1 / 2 - c) * s ^ 2) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, hc_def]
      congr 1
      ring
    rw [e1, e2]
    ring
  have hκ : 0 < 1 / 2 - c := by linarith
  have hint : Integrable (fun s : ℝ ↦ C s * (2 * r s)) := by
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hκ).const_mul _
  have hnn : 0 ≤ᵐ[volume] fun s : ℝ ↦ C s * (2 * r s) :=
    ae_of_all _ fun s ↦ by simp only [hC, hr]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hfun, integral_const_mul,
    integral_gaussian]
  exact ENNReal.ofReal_le_ofReal (gaussian_constant_le hθ (by linarith) hc)

end B0172
