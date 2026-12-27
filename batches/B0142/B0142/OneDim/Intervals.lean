module

public import B0142.OneDim.NormalInverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem gaussianReal_Icc {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 1 (Icc a b) = ENNReal.ofReal (normalCDF b - normalCDF a) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianPDFReal_zero_one,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← normalCDF_sub_eq]

theorem normalPDF_three_ge : 1 / 729 ≤ normalPDF 3 := by
  unfold normalPDF
  have hs : √(2 * π) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [pi_lt_d2]
  have hs0 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h5 : exp 5 < 243 := by
    have h1 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have : exp 5 = exp 1 ^ 5 := by
      rw [← exp_nat_mul]
      norm_num
    rw [this]
    calc exp 1 ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
      _ = 243 := by norm_num
  have he : exp (-5) ≤ exp (-3 ^ 2 / 2) := exp_le_exp.2 (by norm_num)
  have he5 : 1 / 243 ≤ exp (-5) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (exp_pos 5) h5.le
  have hi : 1 / 3 ≤ (√(2 * π))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hs0 hs.le
  calc (1 : ℝ) / 729 = 1 / 3 * (1 / 243) := by norm_num
    _ ≤ (√(2 * π))⁻¹ * exp (-3 ^ 2 / 2) :=
      mul_le_mul hi (he5.trans he) (by norm_num) (by positivity)

theorem gaussianReal_Icc_ge {a b : ℝ} (hab : a ≤ b) (ha : |a| ≤ 3) (hb : |b| ≤ 3) :
    ENNReal.ofReal ((b - a) / 729) ≤ gaussianReal 0 1 (Icc a b) := by
  rw [gaussianReal_Icc hab]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_sub_le_normalCDF_sub ha hb hab
  have h2 := normalPDF_three_ge
  have h3 : 0 ≤ b - a := by linarith
  nlinarith

theorem normalCDF_half_le : normalCDF (1 / 2) ≤ 3 / 4 := by
  have h := normalCDF_sub_le 0 (1 / 2) (by norm_num)
  rw [normalCDF_zero] at h
  have := normalPDF_zero_le_half
  nlinarith [normalPDF_nonneg 0]

theorem integral_sq_gaussianReal : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  rw [h]
  simp

theorem integrable_sq_gaussianReal : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

theorem integral_abs_gaussianReal_le : ∫ z, |z| ∂gaussianReal 0 1 ≤ 1 := by
  have hi : Integrable (fun z : ℝ ↦ (1 + z ^ 2) / 2) (gaussianReal 0 1) :=
    ((integrable_const 1).add integrable_sq_gaussianReal).div_const 2
  have hle := integral_mono ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs hi
    fun z ↦ by
      simp only [id]
      nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1)]
  rw [integral_div, integral_add (integrable_const 1) integrable_sq_gaussianReal,
    integral_sq_gaussianReal] at hle
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one] at hle
  simp only [id] at hle
  linarith

end B0142
