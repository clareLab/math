module

public import B0049.OneDim.Mills
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def tail (y : ℝ) : ℝ := ∫ s in Ioi y, phi s

theorem integral_Ioi_sq_mul_phi (a : ℝ) : ∫ t in Ioi a, t ^ 2 * phi t = a * phi a + tail a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -(s * phi s))
    (f' := fun s ↦ s ^ 2 * phi s - phi s) (a := a) (m := 0)
    (fun s _ ↦ by
      have := ((hasDerivAt_id' s).mul (hasDerivAt_phi s)).neg
      convert this using 1
      ring)
    ((integrable_pow_mul_phi 2).integrableOn.sub integrable_phi.integrableOn)
    (by simpa using tendsto_mul_phi_atTop.neg)
  rw [integral_sub (integrable_pow_mul_phi 2).integrableOn integrable_phi.integrableOn] at h
  rw [tail]
  linarith

theorem tail_eq (y : ℝ) : tail y = 1 / 2 - ∫ s in (0 : ℝ)..y, phi s := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (μ := volume) (f := phi) (a := 0) (b := y)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_Ioi_phi_zero] at h
  rw [tail]
  linarith

theorem hasDerivAt_tail (y : ℝ) : HasDerivAt tail (-phi y) y := by
  have h := (continuous_phi.integral_hasStrictDerivAt 0 y).hasDerivAt
  have h2 := h.const_sub (1 / 2)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  exact tail_eq z

theorem continuous_tail : Continuous tail :=
  continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_tail y).continuousAt

theorem tail_nonneg (y : ℝ) : 0 ≤ tail y :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦ phi_nonneg s

theorem tail_le_one (y : ℝ) : tail y ≤ 1 := by
  rw [tail, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (ae_of_all _ phi_nonneg)

theorem tail_zero : tail 0 = 1 / 2 := integral_Ioi_phi_zero

theorem integral_Ioi_mul_exp (b : ℝ) (hb : 0 < b) :
    ∫ x in Ioi 0, x * exp (-b * x ^ 2) = 1 / (2 * b) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x ↦ -exp (-b * x ^ 2) / (2 * b))
    (f' := fun x ↦ x * exp (-b * x ^ 2)) (a := 0) (m := 0)
    (fun x _ ↦ by
      have := ((((hasDerivAt_pow 2 x).const_mul (-b)).exp).neg).div_const (2 * b)
      convert this using 1
      field_simp
      push_cast
      ring)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
    (by
      have h1 : Tendsto (fun x : ℝ ↦ -b * x ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
      have h2 := ((tendsto_exp_atBot.comp h1).neg).div_const (2 * b)
      simpa using h2)
  rw [h]
  simp
  ring

theorem sector_deriv_integral (k : ℝ) :
    ∫ x in Ioi 0, phi x * (-phi (k * x) * x) = -(1 / (2 * π * (1 + k ^ 2))) := by
  have hb : 0 < (1 + k ^ 2) / 2 := by positivity
  have h := integral_Ioi_mul_exp _ hb
  have e : ∀ x : ℝ, phi x * (-phi (k * x) * x) =
      -((2 * π)⁻¹ * (x * exp (-((1 + k ^ 2) / 2) * x ^ 2))) := by
    intro x
    simp only [phi]
    rw [show (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * (-((√(2 * π))⁻¹ * exp (-(k * x) ^ 2 / 2)) * x) =
      -((√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (x * (exp (-x ^ 2 / 2) * exp (-(k * x) ^ 2 / 2)))) by ring,
      inv_sqrt_two_pi_sq, ← exp_add]
    congr 4
    ring
  simp_rw [e]
  rw [integral_neg, integral_const_mul, h]
  field_simp

theorem sector_mass (k : ℝ) :
    2 * ∫ x in Ioi 0, phi x * tail (k * x) = 1 / 2 - arctan k / π := by
  set f : ℝ → ℝ := fun k ↦ 2 * ∫ x in Ioi 0, phi x * tail (k * x) with hf
  have hderiv : ∀ k₀ : ℝ, HasDerivAt f (-(1 / (π * (1 + k₀ ^ 2)))) k₀ := by
    intro k₀
    have hmeas : ∀ k : ℝ, AEStronglyMeasurable (fun x ↦ phi x * tail (k * x))
        (volume.restrict (Ioi 0)) := fun k ↦
      (continuous_phi.mul (continuous_tail.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    have hint : Integrable (fun x ↦ phi x * tail (k₀ * x)) (volume.restrict (Ioi 0)) := by
      refine Integrable.mono' integrable_phi.integrableOn (hmeas k₀) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (phi_nonneg x), Real.norm_of_nonneg (tail_nonneg _)]
      exact mul_le_of_le_one_right (phi_nonneg x) (tail_le_one _)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun k x ↦ phi x * tail (k * x)) (F' := fun k x ↦ phi x * (-phi (k * x) * x))
      (x₀ := k₀) (s := univ) (bound := fun x ↦ phi 0 * (x ^ 1 * phi x)) univ_mem
      (Eventually.of_forall hmeas) hint
      ((continuous_phi.mul ((continuous_phi.comp (continuous_const.mul continuous_id)).neg.mul
        continuous_id)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx k _ ↦ by
        have hx' : 0 ≤ x := le_of_lt hx
        rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (phi_nonneg _),
          Real.norm_of_nonneg (phi_nonneg _), Real.norm_of_nonneg hx', pow_one]
        calc phi x * (phi (k * x) * x) = phi (k * x) * (x * phi x) := by ring
          _ ≤ phi 0 * (x * phi x) :=
            mul_le_mul_of_nonneg_right (phi_le _) (mul_nonneg hx' (phi_nonneg x)))
      (((integrable_pow_mul_phi 1).const_mul (phi 0)).integrableOn)
      (ae_of_all _ fun x k _ ↦ by
        have := ((hasDerivAt_tail (k * x)).comp k ((hasDerivAt_id k).mul_const x)).const_mul
          (phi x)
        simpa using this)
    have h2 := key.2.const_mul 2
    rw [sector_deriv_integral] at h2
    convert h2 using 1
    field_simp
  have hderiv2 : ∀ k₀ : ℝ, HasDerivAt (fun k ↦ f k - (1 / 2 - arctan k / π)) 0 k₀ := by
    intro k₀
    have h1 := ((hasDerivAt_arctan k₀).div_const π).const_sub (1 / 2)
    convert (hderiv k₀).sub h1 using 1
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun k ↦ (hderiv2 k).differentiableAt)
    (fun k ↦ (hderiv2 k).deriv) k 0
  have hf0 : f 0 = 1 / 2 := by
    simp only [hf, zero_mul, tail_zero]
    rw [integral_mul_const, integral_Ioi_phi_zero]
    norm_num
  simp only [hf0, arctan_zero, zero_div, sub_zero, sub_self] at hconst
  change f k = _
  linarith

theorem arctan_cot {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    arctan (cos θ / sin θ) = π / 2 - θ := by
  rcases h1.lt_or_eq with h1 | h1
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have ht : 0 < tan θ := by rw [tan_eq_sin_div_cos]; positivity
    rw [show cos θ / sin θ = (tan θ)⁻¹ by rw [tan_eq_sin_div_cos, inv_div],
      arctan_inv_of_pos ht, arctan_tan (by linarith) h1]
  · subst h1
    simp

theorem sector_mass_cot {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    2 * ∫ x in Ioi 0, phi x * tail (cos θ / sin θ * x) = θ / π := by
  rw [sector_mass, arctan_cot h0 h1]
  field_simp
  ring

theorem sector_moment {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    ∫ z, mills (cos θ * |z|) ∂gaussianReal 0 1 = √(2 * π) * θ / (π * sin θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  set k := cos θ / sin θ with hk
  have hks : k * sin θ = cos θ := by rw [hk, div_mul_cancel₀ _ hs.ne']
  have hk2 : (1 + k ^ 2) * sin θ ^ 2 = 1 := by
    rw [hk, div_pow, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne'), one_mul]
    linarith [sin_sq_add_cos_sq θ]
  have hA : ∫ x, phi x * tail (k * |x|) = θ / π := by
    rw [integral_even (f := fun x ↦ phi x * tail (k * |x|)) (fun x ↦ by simp [phi_neg, abs_neg]),
      ← sector_mass_cot h0 h1.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [abs_of_pos (show (0 : ℝ) < x from hx), hk]
  have hg : ∀ x, phi x * tail (k * |x|) =
      (2 * π)⁻¹ * (exp (-((1 + k ^ 2) * x ^ 2) / 2) * mills (k * |x|)) := by
    intro x
    rw [tail, ← phi_mul_mills, phi, phi, ← inv_sqrt_two_pi_sq]
    have e : -((1 + k ^ 2) * x ^ 2) / 2 = -x ^ 2 / 2 + -(k * |x|) ^ 2 / 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [e, exp_add]
    ring
  have hsub := Measure.integral_comp_mul_left
    (fun x ↦ (2 * π)⁻¹ * (exp (-((1 + k ^ 2) * x ^ 2) / 2) * mills (k * |x|))) (sin θ)
  have hgz : ∀ z, (2 * π)⁻¹ * (exp (-((1 + k ^ 2) * (sin θ * z) ^ 2) / 2) *
      mills (k * |sin θ * z|)) = (√(2 * π))⁻¹ * (phi z * mills (cos θ * |z|)) := by
    intro z
    have e1 : k * |sin θ * z| = cos θ * |z| := by
      rw [abs_mul, abs_of_pos hs, ← mul_assoc, hks]
    have e2 : (1 + k ^ 2) * (sin θ * z) ^ 2 = z ^ 2 := by
      rw [mul_pow, ← mul_assoc, hk2, one_mul]
    rw [e1, e2, phi, ← inv_sqrt_two_pi_sq]
    ring
  simp only [hgz] at hsub
  have hgA : ∫ x, (2 * π)⁻¹ * (exp (-((1 + k ^ 2) * x ^ 2) / 2) * mills (k * |x|)) = θ / π := by
    rw [← hA]
    congr 1
    ext x
    rw [hg]
  rw [hgA, integral_const_mul, abs_of_pos (inv_pos.2 hs), smul_eq_mul] at hsub
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hpi : 0 < π := pi_pos
  calc ∫ z, phi z * mills (cos θ * |z|)
      = √(2 * π) * ((√(2 * π))⁻¹ * ∫ z, phi z * mills (cos θ * |z|)) := by
        field_simp
    _ = √(2 * π) * ((sin θ)⁻¹ * (θ / π)) := by rw [hsub]
    _ = √(2 * π) * θ / (π * sin θ) := by
        field_simp

end B0049
