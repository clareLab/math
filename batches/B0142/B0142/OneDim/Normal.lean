module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def normalPDF (t : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-t ^ 2 / 2)

noncomputable def normalCDF (x : ℝ) : ℝ := ∫ t in Iic x, normalPDF t

theorem normalPDF_pos (t : ℝ) : 0 < normalPDF t := by
  unfold normalPDF
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem normalPDF_nonneg (t : ℝ) : 0 ≤ normalPDF t := (normalPDF_pos t).le

theorem normalPDF_neg (t : ℝ) : normalPDF (-t) = normalPDF t := by
  simp [normalPDF]

theorem normalPDF_le (t : ℝ) : normalPDF t ≤ normalPDF 0 := by
  unfold normalPDF
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h : exp (-t ^ 2 / 2) ≤ exp (-0 ^ 2 / 2) := exp_le_exp.2 (by nlinarith [sq_nonneg t])
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem normalPDF_zero_le_half : normalPDF 0 ≤ 1 / 2 := by
  unfold normalPDF
  have h4 : (4 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have h2 : (2 : ℝ) ≤ √(2 * π) := (Real.le_sqrt' (by norm_num)).2 (by linarith)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem continuous_normalPDF : Continuous normalPDF := by
  unfold normalPDF
  fun_prop

theorem measurable_normalPDF : Measurable normalPDF := continuous_normalPDF.measurable

theorem gaussianPDFReal_zero_one : gaussianPDFReal 0 1 = normalPDF := by
  ext t
  simp [gaussianPDFReal, normalPDF]

theorem integral_gaussianReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ∫ t, f t ∂gaussianReal 0 1 = ∫ t, normalPDF t • f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianPDFReal_zero_one]

theorem gaussianReal_zero_one_eq : gaussianReal 0 1 = volume.withDensity
    (fun t ↦ ENNReal.ofReal (normalPDF t)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  congr 1
  ext t
  rw [gaussianPDF, gaussianPDFReal_zero_one]

theorem lintegral_gaussianReal_eq (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ t, f t ∂gaussianReal 0 1 = ∫⁻ t, ENNReal.ofReal (normalPDF t) * f t := by
  rw [gaussianReal_zero_one_eq, lintegral_withDensity_eq_lintegral_mul _
    (measurable_normalPDF.ennreal_ofReal) hf]
  rfl

theorem hasDerivAt_normalPDF (t : ℝ) : HasDerivAt normalPDF (-(t * normalPDF t)) t := by
  unfold normalPDF
  have h : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
    have := ((hasDerivAt_pow 2 t).neg).div_const 2
    convert this using 1
    push_cast
    ring
  have := (h.exp).const_mul (√(2 * π))⁻¹
  convert this using 1
  ring

theorem integrable_pow_mul_exp (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-x ^ 2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (n : ℝ)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

theorem integrable_pow_mul_normalPDF (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * normalPDF x) := by
  have := (integrable_pow_mul_exp n).const_mul (√(2 * π))⁻¹
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp only [normalPDF]
  ring

theorem integrable_normalPDF : Integrable normalPDF := by
  simpa using integrable_pow_mul_normalPDF 0

theorem tendsto_normalPDF_atTop : Tendsto normalPDF atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp [normalPDF, neg_div]

theorem integral_normalPDF : ∫ t, normalPDF t = 1 := by
  have := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero
  rwa [gaussianPDFReal_zero_one] at this

theorem integral_Ioi_eq_integral_Iic_neg (x : ℝ) :
    ∫ t in Ioi x, normalPDF t = ∫ t in Iic (-x), normalPDF t := by
  have := integral_comp_neg_Iic (f := normalPDF) (-x)
  simp only [neg_neg, normalPDF_neg] at this
  exact this.symm

theorem integral_Iic_add_Ioi_normalPDF (x : ℝ) :
    (∫ t in Iic x, normalPDF t) + ∫ t in Ioi x, normalPDF t = 1 := by
  rw [intervalIntegral.integral_Iic_add_Ioi integrable_normalPDF.integrableOn
    integrable_normalPDF.integrableOn, integral_normalPDF]

theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  unfold normalCDF
  rw [← integral_Ioi_eq_integral_Iic_neg]
  linarith [integral_Iic_add_Ioi_normalPDF x]

theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have := normalCDF_neg 0
  rw [neg_zero] at this
  linarith

theorem normalCDF_eq_add (x : ℝ) :
    normalCDF x = 1 / 2 + ∫ t in (0 : ℝ)..x, normalPDF t := by
  rw [← normalCDF_zero, ← intervalIntegral.integral_Iic_sub_Iic
    integrable_normalPDF.integrableOn integrable_normalPDF.integrableOn]
  unfold normalCDF
  ring

theorem hasDerivAt_normalCDF (x : ℝ) : HasDerivAt normalCDF (normalPDF x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
    (integrable_normalPDF.intervalIntegrable)
    (continuous_normalPDF.stronglyMeasurableAtFilter _ _) continuous_normalPDF.continuousAt
  have h2 := h.const_add (1 / 2)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact normalCDF_eq_add y

theorem deriv_normalCDF : deriv normalCDF = normalPDF :=
  funext fun x ↦ (hasDerivAt_normalCDF x).deriv

theorem differentiable_normalCDF : Differentiable ℝ normalCDF :=
  fun x ↦ (hasDerivAt_normalCDF x).differentiableAt

theorem continuous_normalCDF : Continuous normalCDF := differentiable_normalCDF.continuous

theorem strictMono_normalCDF : StrictMono normalCDF :=
  strictMono_of_deriv_pos fun x ↦ by rw [deriv_normalCDF]; exact normalPDF_pos x

theorem normalCDF_nonneg (x : ℝ) : 0 ≤ normalCDF x :=
  setIntegral_nonneg measurableSet_Iic fun t _ ↦ normalPDF_nonneg t

theorem normalCDF_pos (x : ℝ) : 0 < normalCDF x :=
  lt_of_le_of_lt (normalCDF_nonneg (x - 1)) (strictMono_normalCDF (by linarith))

theorem normalCDF_lt_one (x : ℝ) : normalCDF x < 1 := by
  have h := normalCDF_pos (-x)
  rw [normalCDF_neg] at h
  linarith

theorem normalCDF_mem_Ioo (x : ℝ) : normalCDF x ∈ Ioo 0 1 :=
  ⟨normalCDF_pos x, normalCDF_lt_one x⟩

theorem cdf_gaussianReal_zero_one (x : ℝ) : cdf (gaussianReal 0 1) x = normalCDF x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    gaussianPDFReal_zero_one]
  exact ENNReal.toReal_ofReal (normalCDF_nonneg x)

theorem cdf_gaussianReal_zero_one_eq : cdf (gaussianReal 0 1) = normalCDF :=
  funext cdf_gaussianReal_zero_one

theorem tendsto_normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  rw [← cdf_gaussianReal_zero_one_eq]
  exact tendsto_cdf_atBot _

theorem tendsto_normalCDF_atTop : Tendsto normalCDF atTop (𝓝 1) := by
  rw [← cdf_gaussianReal_zero_one_eq]
  exact tendsto_cdf_atTop _

theorem gaussianReal_Iic (x : ℝ) :
    gaussianReal 0 1 (Iic x) = ENNReal.ofReal (normalCDF x) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianPDFReal_zero_one]
  rfl

theorem lipschitzWith_normalCDF : LipschitzWith (normalPDF 0).toNNReal normalCDF := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_normalCDF fun x ↦ ?_
  rw [deriv_normalCDF, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos (normalPDF_pos x), Real.coe_toNNReal _ (normalPDF_nonneg 0)]
  exact normalPDF_le x

end B0142
