module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def phi (t : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-t ^ 2 / 2)

theorem sqrt_two_pi_eq : √(2 * π) = 2 * √(π / 2) := by
  rw [show 2 * π = 4 * (π / 2) by ring, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem inv_sqrt_two_pi_sq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem sqrt_pi_div_two_pos : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)

theorem phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := (phi_pos t).le

theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp [phi]

theorem sqrt_two_pi_mul_phi_zero : √(2 * π) * phi 0 = 1 := by
  simp only [phi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'

theorem phi_le (t : ℝ) : phi t ≤ phi 0 := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h : exp (-t ^ 2 / 2) ≤ exp (-0 ^ 2 / 2) := exp_le_exp.2 (by nlinarith [sq_nonneg t])
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

theorem measurable_phi : Measurable phi := continuous_phi.measurable

theorem gaussianPDFReal_zero_one : gaussianPDFReal 0 1 = phi := by
  ext t
  simp [gaussianPDFReal, phi]

theorem integral_gaussianReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ∫ t, f t ∂gaussianReal 0 1 = ∫ t, phi t • f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianPDFReal_zero_one]

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phi (-(t * phi t)) t := by
  unfold phi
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

theorem integrable_pow_mul_phi (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * phi x) := by
  have := (integrable_pow_mul_exp n).const_mul (√(2 * π))⁻¹
  refine this.congr (ae_of_all _ fun x ↦ ?_)
  simp only [phi]
  ring

theorem integrable_phi : Integrable phi := by
  simpa using integrable_pow_mul_phi 0

theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have h2 := (tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp [phi, neg_div]

theorem integral_Ioi_mul_phi (t : ℝ) : ∫ s in Ioi t, s * phi s = phi t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -phi s)
    (f' := fun s ↦ s * phi s) (a := t) (m := 0)
    (fun s _ ↦ by
      have h := (hasDerivAt_phi s).neg
      rw [neg_neg] at h
      exact h)
    (by simpa using (integrable_pow_mul_phi 1).integrableOn)
    (by simpa using tendsto_phi_atTop.neg)
  rw [h]
  ring

theorem integral_Ici_mul_phi (t : ℝ) : ∫ s in Ici t, s * phi s = phi t := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_mul_phi]

theorem integral_phi : ∫ t, phi t = 1 := by
  have := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero
  rwa [gaussianPDFReal_zero_one] at this

theorem integral_Ioi_phi_zero : ∫ t in Ioi 0, phi t = 1 / 2 := by
  have hs : ∫ t in Iic 0, phi t = ∫ t in Ioi 0, phi t := by
    have := integral_comp_neg_Iic (f := phi) 0
    simp only [neg_zero, phi_neg] at this
    rw [← this]
  have hsum := intervalIntegral.integral_Iic_add_Ioi (f := phi) (b := 0)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [hs, integral_phi] at hsum
  linarith

theorem tendsto_mul_phi_atTop : Tendsto (fun s ↦ s * phi s) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
    (exp (1 / 2) * (√(2 * π))⁻¹)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact mul_nonneg hs (phi_nonneg s)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [pow_one, phi]
    have h1 : exp (-s ^ 2 / 2) ≤ exp (1 / 2) * exp (-s) := by
      rw [← exp_add]
      apply exp_le_exp.2
      nlinarith [sq_nonneg (s - 1)]
    have h2 : 0 ≤ (√(2 * π))⁻¹ * s := by positivity
    calc s * ((√(2 * π))⁻¹ * exp (-s ^ 2 / 2)) = (√(2 * π))⁻¹ * s * exp (-s ^ 2 / 2) := by
          ring
      _ ≤ (√(2 * π))⁻¹ * s * (exp (1 / 2) * exp (-s)) := by gcongr
      _ = exp (1 / 2) * (√(2 * π))⁻¹ * (s * exp (-s)) := by ring

end B0049
