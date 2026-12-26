module

public import B0129.QuadraticMeasure

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped Interval
open B0070

theorem integral_phi_interval (b u : ℝ) : ∫ t in b..u, phi t = normalCdf u - normalCdf b :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_normalCdf t)
    (continuous_phi.intervalIntegrable _ _)

theorem abs_intervalIntegral_le {f : ℝ → ℝ} (hf : ∀ t, |f t| ≤ 1) (b u : ℝ) :
    |∫ t in b..u, f t| ≤ |u - b| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := u) (C := 1) (f := f)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hf t)
  rwa [Real.norm_eq_abs, one_mul] at this

theorem abs_normalCdf_mul_phi_le_one (z t : ℝ) : |normalCdf z * phi t| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (normalCdf_nonneg z), abs_of_pos (phi_pos t)]
  calc _ ≤ 1 * 1 := mul_le_mul (normalCdf_le_one z) (phi_le_one t) (phi_pos t).le zero_le_one
    _ = 1 := one_mul 1

theorem abs_normalCdf_sub_mul_phi_le_one (z w t : ℝ) :
    |(normalCdf z - normalCdf w) * phi t| ≤ 1 := by
  rw [abs_mul, abs_of_pos (phi_pos t)]
  have h : |normalCdf z - normalCdf w| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [normalCdf_nonneg z, normalCdf_le_one z, normalCdf_nonneg w,
      normalCdf_le_one w]
  calc _ ≤ 1 * 1 := mul_le_mul h (phi_le_one t) (phi_pos t).le zero_le_one
    _ = 1 := one_mul 1

theorem abs_le_one_add_abs_pow_three (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_nonneg (abs_nonneg x) 3]
  · nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.2 (one_le_pow₀ h : (1 : ℝ) ≤ |x| ^ 2))]

theorem integrable_abs_of_integrable_abs_pow_three {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ} (hm : Measurable h)
    (h3 : Integrable (fun y ↦ |h y| ^ 3) μ) : Integrable (fun y ↦ |h y|) μ :=
  ((integrable_const (1 : ℝ)).add h3).mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le_one_add_abs_pow_three (h y))

theorem abs_linear_term_sub_le {ρ s b : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) {h : ℝ → ℝ} (hh : Continuous h)
    (h2 : Integrable (fun y ↦ h y ^ 2) (gaussianReal 0 1))
    (h3 : Integrable (fun y ↦ |h y| ^ 3) (gaussianReal 0 1))
    (hmeasure : ∫ y, (normalCdf (b + h y) - normalCdf b) ∂gaussianReal 0 1 = 0) :
    |∫ y, (∫ t in b..b + h y, normalCdf ((ρ * t - b) / s) * phi t) ∂gaussianReal 0 1 -
        ρ / s * phi ((ρ * b - b) / s) * phi b * (∫ y, h y ^ 2 ∂gaussianReal 0 1) / 2| ≤
      ((ρ / s) ^ 2 + ρ / s) * ∫ y, |h y| ^ 3 ∂gaussianReal 0 1 := by
  have hc1 : Continuous fun t ↦ normalCdf ((ρ * t - b) / s) * phi t :=
    (continuous_normalCdf.comp (by fun_prop)).mul continuous_phi
  have hc2 : Continuous fun t ↦ normalCdf ((ρ * b - b) / s) * phi t :=
    continuous_const.mul continuous_phi
  have hk : ∀ y, ∫ t in b..b + h y, normalCdf ((ρ * t - b) / s) * phi t =
      (∫ t in b..b + h y, (normalCdf ((ρ * b - b) / s + ρ / s * (t - b)) -
        normalCdf ((ρ * b - b) / s)) * phi t) +
        normalCdf ((ρ * b - b) / s) * (normalCdf (b + h y) - normalCdf b) := by
    intro y
    have e2 : (fun t ↦ (normalCdf ((ρ * b - b) / s + ρ / s * (t - b)) -
        normalCdf ((ρ * b - b) / s)) * phi t) = fun t ↦ normalCdf ((ρ * t - b) / s) * phi t -
          normalCdf ((ρ * b - b) / s) * phi t := by
      funext t
      rw [show (ρ * b - b) / s + ρ / s * (t - b) = (ρ * t - b) / s by ring]
      ring
    rw [e2, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_phi_interval]
    ring
  have hk1c : Continuous fun y ↦ ∫ t in b..b + h y, normalCdf ((ρ * t - b) / s) * phi t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) t ↦ normalCdf ((ρ * t - b) / s) * phi t)
      (hc1.comp continuous_snd) (by fun_prop)
  have hk1 : Integrable (fun y ↦ ∫ t in b..b + h y, normalCdf ((ρ * t - b) / s) * phi t)
      (gaussianReal 0 1) := by
    refine (integrable_abs_of_integrable_abs_pow_three hh.measurable h3).mono'
      hk1c.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have := abs_intervalIntegral_le (fun t ↦ abs_normalCdf_mul_phi_le_one ((ρ * t - b) / s) t)
      b (b + h y)
    rwa [add_sub_cancel_left] at this
  have hD : Integrable (fun y ↦ normalCdf (b + h y) - normalCdf b) (gaussianReal 0 1) :=
    integrable_normalCdf_sub_comp (by fun_prop) b
  have hK : Integrable (fun y ↦ ∫ t in b..b + h y, (normalCdf ((ρ * b - b) / s + ρ / s * (t - b)) -
      normalCdf ((ρ * b - b) / s)) * phi t) (gaussianReal 0 1) := by
    refine (hk1.sub (hD.const_mul (normalCdf ((ρ * b - b) / s)))).congr
      (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.sub_apply]
    linarith [hk y]
  have hη : ∫ y, (∫ t in b..b + h y, normalCdf ((ρ * t - b) / s) * phi t) ∂gaussianReal 0 1 =
      ∫ y, (∫ t in b..b + h y, (normalCdf ((ρ * b - b) / s + ρ / s * (t - b)) -
        normalCdf ((ρ * b - b) / s)) * phi t) ∂gaussianReal 0 1 := by
    rw [integral_congr_ae (ae_of_all _ hk), integral_add hK (hD.const_mul _), integral_const_mul,
      hmeasure, mul_zero, add_zero]
  have i4 := (h2.const_mul (ρ / s * phi ((ρ * b - b) / s) * phi b)).div_const 2
  rw [hη, show ρ / s * phi ((ρ * b - b) / s) * phi b * (∫ y, h y ^ 2 ∂gaussianReal 0 1) / 2 =
      ∫ y, ρ / s * phi ((ρ * b - b) / s) * phi b * h y ^ 2 / 2 ∂gaussianReal 0 1 by
    rw [integral_div, integral_const_mul], ← integral_sub hK i4, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hK.sub i4).abs (h3.const_mul _)
    fun y ↦ ?_)
  have := abs_integral_normalCdf_sub_mul_phi_le (ρ / s) ((ρ * b - b) / s) b (h y)
  rw [abs_of_nonneg (div_nonneg hρ hs.le)] at this
  exact this

theorem abs_bilinear_term_sub_le {ρ s b : ℝ} (hs : 0 < s) {h₁ h₂ : ℝ × ℝ → ℝ} (hc₁ : Continuous h₁)
    (hc₂ : Continuous h₂)
    (i₁ : Integrable (fun q ↦ |h₁ q| ^ 3) ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (i₂ : Integrable (fun q ↦ |h₂ q| ^ 3) ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (i₁₂ : Integrable (fun q ↦ h₁ q * h₂ q) ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    |∫ q, (∫ t in b..b + h₂ q, (normalCdf ((ρ * t - b) / s) -
        normalCdf ((ρ * t - (b + h₁ q)) / s)) * phi t) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) -
        phi b * phi ((ρ * b - b) / s) / s *
          ∫ q, h₁ q * h₂ q ∂(gaussianReal 0 1).prod (gaussianReal 0 1)| ≤
      (1 / s ^ 2 + (1 + |ρ| / s) / s) *
        (∫ q, |h₁ q| ^ 3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) +
          ∫ q, |h₂ q| ^ 3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hNc : Continuous fun q ↦ ∫ t in b..b + h₂ q, (normalCdf ((ρ * t - b) / s) -
      normalCdf ((ρ * t - (b + h₁ q)) / s)) * phi t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q t ↦ (normalCdf ((ρ * t - b) / s) - normalCdf ((ρ * t - (b + h₁ q)) / s)) *
        phi t)
      (((continuous_normalCdf.comp (by fun_prop)).sub (continuous_normalCdf.comp
        (by fun_prop))).mul (continuous_phi.comp continuous_snd)) (by fun_prop)
  have hN : Integrable (fun q ↦ ∫ t in b..b + h₂ q, (normalCdf ((ρ * t - b) / s) -
      normalCdf ((ρ * t - (b + h₁ q)) / s)) * phi t)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine (integrable_abs_of_integrable_abs_pow_three hc₂.measurable i₂).mono'
      hNc.measurable.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have := abs_intervalIntegral_le (fun t ↦ abs_normalCdf_sub_mul_phi_le_one
      ((ρ * t - b) / s) ((ρ * t - (b + h₁ q)) / s) t) b (b + h₂ q)
    rwa [add_sub_cancel_left] at this
  have i5 := i₁₂.const_mul (phi b * phi ((ρ * b - b) / s) / s)
  rw [← integral_const_mul, ← integral_sub hN i5, ← integral_add i₁ i₂, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hN.sub i5).abs
    ((i₁.add i₂).const_mul _) fun q ↦ ?_)
  have := abs_integral_normalCdf_sub_normalCdf_le hs ρ b (h₁ q) (h₂ q)
  show |(∫ t in b..b + h₂ q, (normalCdf ((ρ * t - b) / s) -
      normalCdf ((ρ * t - (b + h₁ q)) / s)) * phi t) -
      phi b * phi ((ρ * b - b) / s) / s * (h₁ q * h₂ q)| ≤
    (1 / s ^ 2 + (1 + |ρ| / s) / s) * (|h₁ q| ^ 3 + |h₂ q| ^ 3)
  rw [← mul_assoc]
  exact this

theorem abs_symmDiff_sub_le (b : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    (h2 : Integrable (fun y ↦ h y ^ 2) (gaussianReal 0 1))
    (h1 : Integrable (fun y ↦ |h y|) (gaussianReal 0 1)) :
    |∫ y, |normalCdf (b + h y) - normalCdf b| ∂gaussianReal 0 1 -
        phi b * ∫ y, |h y| ∂gaussianReal 0 1| ≤ ∫ y, h y ^ 2 ∂gaussianReal 0 1 := by
  have hA : Integrable (fun y ↦ |normalCdf (b + h y) - normalCdf b|) (gaussianReal 0 1) :=
    (integrable_normalCdf_sub_comp (f := fun y ↦ b + h y) (by fun_prop) b).abs
  rw [← integral_const_mul, ← integral_sub hA (h1.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono (hA.sub (h1.const_mul _)).abs h2
    fun y ↦ ?_)
  show abs (|normalCdf (b + h y) - normalCdf b| - phi b * |h y|) ≤ h y ^ 2
  have := abs_normalCdf_sub_sub_le b (h y)
  calc _ = abs (|normalCdf (b + h y) - normalCdf b| - |phi b * h y|) := by
        rw [abs_mul, abs_of_pos (phi_pos b)]
    _ ≤ |normalCdf (b + h y) - normalCdf b - phi b * h y| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ _ := this

end B0129
