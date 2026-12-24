module

public import B0049.OneDim.Constants
public import B0049.OneDim.MonotoneRatio
public import B0049.OneDim.Variance

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set

noncomputable def millsDiffRatio (c : ℝ) : ℝ :=
  (√(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1) / (√(π / 2) - mills c)

noncomputable def meanOneSubExp (s : ℝ) : ℝ :=
  ∫ z, (1 - exp (-(s * (|z| / √(π / 2))))) ∂gaussianReal 0 1

noncomputable def meanAbsMulExp (r : ℝ) : ℝ :=
  ∫ z, |z| / √(π / 2) * exp (r * (1 - |z| / √(π / 2))) ∂gaussianReal 0 1

theorem integral_abs_gaussianReal : ∫ z, |z| ∂gaussianReal 0 1 = 1 / √(π / 2) := by
  rw [integral_gaussianReal_eq]
  rw [integral_even (f := fun z ↦ phi z • |z|) (fun z ↦ by simp [phi_neg])]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ z * phi z)
    (fun z hz ↦ by simp [abs_of_pos (show (0 : ℝ) < z from hz), mul_comm]),
    integral_Ioi_mul_phi, phi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  rw [sqrt_two_pi_eq]
  have := sqrt_pi_div_two_pos
  field_simp

theorem integrable_abs_gaussianReal : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
  (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs

theorem integrable_sq_gaussianReal : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) ((2 : ℕ) : ENNReal) (gaussianReal 0 1) := by
    simpa using IsGaussian.memLp_two_id (μ := gaussianReal 0 1)
  simpa using h.integrable_norm_pow two_ne_zero

theorem meanAbsMulExp_monotoneOn : MonotoneOn meanAbsMulExp (Ici 0) := by
  intro r hr r' _ hrr'
  rw [mem_Ici] at hr
  set κ := √(π / 2)
  have hκ := sqrt_pi_div_two_pos
  set U : ℝ → ℝ := fun z ↦ |z| / κ
  have hU0 : ∀ z, 0 ≤ U z := fun z ↦ div_nonneg (abs_nonneg z) hκ.le
  have hb : ∀ (s : ℝ), 0 ≤ s →
      Integrable (fun z ↦ U z * exp (s * (1 - U z))) (gaussianReal 0 1) := by
    intro s hs
    refine (integrable_abs_gaussianReal.div_const κ |>.mul_const (exp s)).mono'
      ((by fun_prop : Continuous fun z : ℝ ↦
        |z| / κ * exp (s * (1 - |z| / κ))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hU0 z), abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hU0 z)
    nlinarith [hU0 z]
  have hpt : ∀ z, U z * (1 - U z) * (r' - r) ≤
      U z * exp (r' * (1 - U z)) - U z * exp (r * (1 - U z)) := by
    intro z
    have h1 : exp (r * (1 - U z)) * ((r' - r) * (1 - U z) + 1) ≤ exp (r' * (1 - U z)) := by
      have := add_one_le_exp ((r' - r) * (1 - U z))
      calc exp (r * (1 - U z)) * ((r' - r) * (1 - U z) + 1)
          ≤ exp (r * (1 - U z)) * exp ((r' - r) * (1 - U z)) :=
            mul_le_mul_of_nonneg_left this (exp_pos _).le
        _ = exp (r' * (1 - U z)) := by rw [← exp_add]; ring_nf
    have h2 : (1 - U z) * (r' - r) ≤ exp (r * (1 - U z)) * (1 - U z) * (r' - r) := by
      rcases le_total (U z) 1 with hu | hu
      · have : 1 ≤ exp (r * (1 - U z)) := one_le_exp (mul_nonneg hr (by linarith))
        have h3 : 0 ≤ (1 - U z) * (r' - r) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have : exp (r * (1 - U z)) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hr
          (by linarith))
        have h3 : (1 - U z) * (r' - r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)
        nlinarith
    have hU := hU0 z
    nlinarith [mul_le_mul_of_nonneg_left h1 hU, mul_le_mul_of_nonneg_left h2 hU]
  have hEU : ∫ z, U z * (1 - U z) ∂gaussianReal 0 1 = 0 := by
    have e : (fun z ↦ U z * (1 - U z)) = fun z ↦ κ⁻¹ * |z| - κ⁻¹ ^ 2 * z ^ 2 := by
      ext z
      have h := sq_abs z
      simp only [U, div_eq_inv_mul]
      linear_combination (-κ⁻¹ ^ 2) * h
    rw [e, integral_sub (integrable_abs_gaussianReal.const_mul _)
      (integrable_sq_gaussianReal.const_mul _), integral_const_mul, integral_const_mul,
      integral_abs_gaussianReal, integral_gaussianReal_eq]
    simp_rw [smul_eq_mul, mul_comm (phi _)]
    rw [integral_sq_mul_phi]
    field_simp
    ring
  have hint1 : Integrable (fun z ↦ U z * (1 - U z) * (r' - r)) (gaussianReal 0 1) := by
    have e : (fun z ↦ U z * (1 - U z) * (r' - r)) =
        fun z ↦ (r' - r) * (κ⁻¹ * |z| - κ⁻¹ ^ 2 * z ^ 2) := by
      ext z
      have h := sq_abs z
      simp only [U, div_eq_inv_mul]
      linear_combination (-(r' - r) * κ⁻¹ ^ 2) * h
    rw [e]
    exact ((integrable_abs_gaussianReal.const_mul _).sub
      (integrable_sq_gaussianReal.const_mul _)).const_mul _
  have hsub : Integrable (fun z ↦ U z * exp (r' * (1 - U z)) - U z * exp (r * (1 - U z)))
      (gaussianReal 0 1) := (hb r' (le_trans hr hrr')).sub (hb r hr)
  have h := integral_mono hint1 hsub hpt
  rw [integral_mul_const, hEU, zero_mul, integral_sub (hb r' (le_trans hr hrr')) (hb r hr)] at h
  simp only [meanAbsMulExp]
  linarith

theorem meanOneSubExp_eq {s : ℝ} (hs : 0 ≤ s) :
    meanOneSubExp s = ∫ r in (0 : ℝ)..s, exp (-r) * meanAbsMulExp r := by
  rw [meanOneSubExp]
  set κ := √(π / 2)
  have hκ := sqrt_pi_div_two_pos
  have hpt : ∀ z : ℝ, 1 - exp (-(s * (|z| / κ))) =
      ∫ r in (0 : ℝ)..s, exp (-r) * (|z| / κ * exp (r * (1 - |z| / κ))) := by
    intro z
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := fun r ↦ -exp (-(r * (|z| / κ))))
      (f' := fun r ↦ exp (-r) * (|z| / κ * exp (r * (1 - |z| / κ))))
      (fun r _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ -(r * (|z| / κ))) (-(|z| / κ)) r := by
          have h0 := ((hasDerivAt_id' r).mul_const (|z| / κ)).neg
          rw [one_mul] at h0
          exact h0
        have h2 := h1.exp.neg
        convert h2 using 1
        have h3 : exp (-r) * exp (r * (1 - |z| / κ)) = exp (-(r * (|z| / κ))) := by
          rw [← exp_add]
          congr 1
          ring
        linear_combination (|z| / κ) * h3)
      (by
        apply Continuous.intervalIntegrable
        fun_prop)
    rw [h]
    simp only [zero_mul, neg_zero, exp_zero]
    ring
  simp_rw [hpt, intervalIntegral.integral_of_le hs]
  have hint : Integrable (Function.uncurry fun (z : ℝ) (r : ℝ) ↦
      exp (-r) * (|z| / κ * exp (r * (1 - |z| / κ))))
      ((gaussianReal 0 1).prod (volume.restrict (Ioc 0 s))) := by
    have hb := (integrable_abs_gaussianReal.div_const κ).mul_prod
      (integrable_const (1 : ℝ) (μ := volume.restrict (Ioc (0 : ℝ) s)))
    refine hb.mono' (by
      apply Continuous.aestronglyMeasurable
      simp only [Function.uncurry_def]
      fun_prop) ?_
    have hae : ∀ᵐ p ∂((gaussianReal 0 1).prod (volume.restrict (Ioc (0 : ℝ) s))),
        p.2 ∈ Ioc 0 s :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry_def, mul_one, Real.norm_eq_abs]
    rw [show exp (-p.2) * (|p.1| / κ * exp (p.2 * (1 - |p.1| / κ))) =
      |p.1| / κ * exp (-(p.2 * (|p.1| / κ))) by
        rw [mul_left_comm, ← exp_add]
        ring_nf]
    rw [abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hκ.le), abs_of_pos (exp_pos _)]
    refine mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hκ.le) (exp_le_one_iff.2 ?_)
    have := mul_nonneg hp.1.le (div_nonneg (abs_nonneg p.1) hκ.le)
    linarith
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  simp only [meanAbsMulExp]
  rw [integral_const_mul]

theorem meanOneSubExp_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ meanOneSubExp s := by
  refine integral_nonneg fun z ↦ ?_
  have : 0 ≤ s * (|z| / √(π / 2)) :=
    mul_nonneg hs (div_nonneg (abs_nonneg z) sqrt_pi_div_two_pos.le)
  have : exp (-(s * (|z| / √(π / 2)))) ≤ 1 := exp_le_one_iff.2 (by linarith)
  simp only [Pi.zero_apply]
  linarith

theorem meanOneSubExp_le_one (s : ℝ) (hs : 0 ≤ s) : meanOneSubExp s ≤ 1 := by
  have h : meanOneSubExp s ≤ ∫ _z, (1 : ℝ) ∂gaussianReal 0 1 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_) (integrable_const 1)
      (ae_of_all _ fun z ↦ ?_)
    · have : 0 ≤ s * (|z| / √(π / 2)) :=
        mul_nonneg hs (div_nonneg (abs_nonneg z) sqrt_pi_div_two_pos.le)
      have : exp (-(s * (|z| / √(π / 2)))) ≤ 1 := exp_le_one_iff.2 (by linarith)
      simp only [Pi.zero_apply]
      linarith
    · simp only
      linarith [exp_pos (-(s * (|z| / √(π / 2))))]
  simpa using h

theorem monotoneOn_meanOneSubExp_div :
    MonotoneOn (fun s ↦ meanOneSubExp s / (1 - exp (-s))) (Ioi 0) := by
  intro s hs s' hs' hss'
  simp only [mem_Ioi] at hs hs'
  have hB : ∀ t, 0 < t → 0 < 1 - exp (-t) := fun t ht ↦ by
    have : exp (-t) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have hBint : ∀ t : ℝ, 0 ≤ t → 1 - exp (-t) = ∫ r in (0 : ℝ)..t, exp (-r) := by
    intro t _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun r ↦ -exp (-r)) (f' := fun r ↦ exp (-r))
      (fun r _ ↦ by
        have h := ((hasDerivAt_neg r).exp).neg
        simp only [mul_neg, mul_one, neg_neg] at h
        exact h)
      (by
        apply Continuous.intervalIntegrable
        fun_prop)
    rw [h]
    simp
    ring
  have hρint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun r ↦ exp (-r) * meanAbsMulExp r) volume a b := by
    intro a b ha hb
    have hmono : MonotoneOn meanAbsMulExp (uIcc a b) := meanAbsMulExp_monotoneOn.mono fun r hr ↦ by
      simp only [mem_Ici]
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hr
        linarith [hr.1]
      · rw [uIcc_of_ge h] at hr
        linarith [hr.1]
    exact hmono.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hA1 : meanOneSubExp s ≤ meanAbsMulExp s * (1 - exp (-s)) := by
    rw [meanOneSubExp_eq hs.le, hBint s hs.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.le (hρint 0 s le_rfl hs.le)
      (by
        apply Continuous.intervalIntegrable
        fun_prop) fun r hr ↦ ?_
    rw [mul_comm (meanAbsMulExp s)]
    exact mul_le_mul_of_nonneg_left (meanAbsMulExp_monotoneOn hr.1 hs.le hr.2) (exp_pos _).le
  have hA2 :
      meanOneSubExp s + meanAbsMulExp s * ((1 - exp (-s')) - (1 - exp (-s))) ≤
        meanOneSubExp s' := by
    have hexp : ∀ a b : ℝ, IntervalIntegrable (fun r ↦ exp (-r)) volume a b := fun a b ↦ by
      apply Continuous.intervalIntegrable
      fun_prop
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hρint 0 s le_rfl hs.le)
      (hρint s s' hs.le hs'.le)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hexp 0 s) (hexp s s')
    rw [meanOneSubExp_eq hs.le, meanOneSubExp_eq hs'.le, hBint s' hs'.le, hBint s hs.le, ← e1, ← e2,
      add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
    have : ∫ r in s..s', meanAbsMulExp s * exp (-r) ≤ ∫ r in s..s', exp (-r) * meanAbsMulExp r := by
      refine intervalIntegral.integral_mono_on hss' (by
        apply Continuous.intervalIntegrable
        fun_prop) (hρint s s' hs.le hs'.le) fun r hr ↦ ?_
      rw [mul_comm (meanAbsMulExp s)]
      exact mul_le_mul_of_nonneg_left
        (meanAbsMulExp_monotoneOn hs.le (le_trans hs.le hr.1) hr.1) (exp_pos _).le
    linarith
  have hBB : 1 - exp (-s) ≤ 1 - exp (-s') := by
    have : exp (-s') ≤ exp (-s) := exp_le_exp.2 (by linarith)
    linarith
  rw [div_le_div_iff₀ (hB s hs) (hB s' hs')]
  nlinarith [hB s hs, mul_le_mul_of_nonneg_left hA2 (hB s hs).le,
    mul_le_mul_of_nonneg_left hA1 (sub_nonneg.2 hBB)]

theorem setIntegral_Ioi_comp_mul (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi 0, exp (-u ^ 2 / 2) * F (c * u) =
      c⁻¹ * ∫ s in Ioi 0, exp (-(s / c) ^ 2 / 2) * F s := by
  have h := integral_comp_mul_left_Ioi (fun s ↦ exp (-(s / c) ^ 2 / 2) * F s) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [mul_div_cancel_left₀ _ hc.ne']

theorem measurable_meanOneSubExp : Measurable meanOneSubExp := by
  have : StronglyMeasurable (fun p : ℝ × ℝ ↦ 1 - exp (-(p.1 * (|p.2| / √(π / 2))))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      1 - exp (-(p.1 * (|p.2| / √(π / 2))))).stronglyMeasurable
  exact (this.integral_prod_right' (ν := gaussianReal 0 1)).measurable

theorem millsDiffRatio_num_eq {c : ℝ} (hc : 0 < c) :
    √(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 =
      ∫ u in Ioi 0, exp (-u ^ 2 / 2) * meanOneSubExp (c * u) := by
  set κ := √(π / 2)
  have hκ := sqrt_pi_div_two_pos
  have hm : Measurable (fun z : ℝ ↦ mills (c / κ * |z|)) :=
    antitone_mills.measurable.comp (measurable_const.mul continuous_abs.measurable)
  have hmi : Integrable (fun z : ℝ ↦ mills (c / κ * |z|)) (gaussianReal 0 1) :=
    Integrable.of_bound hm.aestronglyMeasurable κ (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mills_pos _).le]
      exact mills_le (mul_nonneg (div_nonneg hc.le hκ.le) (abs_nonneg z)))
  have hκint : ∫ _z, κ ∂gaussianReal 0 1 = κ := by simp
  have hsub : κ - ∫ z, mills (c / κ * |z|) ∂gaussianReal 0 1 =
      ∫ z, (κ - mills (c / κ * |z|)) ∂gaussianReal 0 1 := by
    rw [integral_sub (integrable_const κ) hmi, hκint]
  have hg : ∀ t, κ - mills t = ∫ u in Ioi 0, exp (-u ^ 2 / 2) * (1 - exp (-(t * u))) :=
    fun t ↦ sqrt_pi_div_two_sub_mills_eq t
  rw [hsub]
  simp_rw [hg]
  have hint : Integrable (Function.uncurry fun (z : ℝ) (u : ℝ) ↦
      exp (-u ^ 2 / 2) * (1 - exp (-(c / κ * |z| * u))))
      ((gaussianReal 0 1).prod (volume.restrict (Ioi 0))) := by
    have hb := (integrable_const (1 : ℝ) (μ := gaussianReal 0 1)).mul_prod
      ((integrable_pow_mul_exp 0).integrableOn (s := Ioi (0 : ℝ)))
    refine hb.mono' (by
      apply Continuous.aestronglyMeasurable
      simp only [Function.uncurry_def]
      fun_prop) ?_
    have hae : ∀ᵐ p ∂((gaussianReal 0 1).prod (volume.restrict (Ioi (0 : ℝ)))), p.2 ∈ Ioi 0 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry_def, pow_zero, one_mul, Real.norm_eq_abs]
    have h0 : 0 ≤ c / κ * |p.1| * p.2 :=
      mul_nonneg (mul_nonneg (div_nonneg hc.le hκ.le) (abs_nonneg _)) (le_of_lt hp)
    have h1 : exp (-(c / κ * |p.1| * p.2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith [exp_pos (-(c / κ * |p.1| * p.2))]))]
    exact mul_le_of_le_one_right (exp_pos _).le (by linarith [exp_pos (-(c / κ * |p.1| * p.2))])
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [meanOneSubExp]
  rw [integral_const_mul]
  congr 2
  ext z
  congr 3
  ring

theorem millsDiffRatio_eq {c : ℝ} (hc : 0 < c) :
    millsDiffRatio c = (∫ s in Ioi 0, exp (-(s / c) ^ 2 / 2) * meanOneSubExp s) /
      ∫ s in Ioi 0, exp (-(s / c) ^ 2 / 2) * (1 - exp (-s)) := by
  have h1 := setIntegral_Ioi_comp_mul meanOneSubExp hc
  have h2 := setIntegral_Ioi_comp_mul (fun s ↦ 1 - exp (-s)) hc
  rw [millsDiffRatio, millsDiffRatio_num_eq hc, sqrt_pi_div_two_sub_mills_eq, h1, h2,
    mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

theorem integrableOn_gauss_scaled {c : ℝ} (hc : 0 < c) {F : ℝ → ℝ} (hF : Measurable F)
    (hF0 : ∀ s, 0 < s → 0 ≤ F s) (hF1 : ∀ s, 0 < s → F s ≤ 1) :
    IntegrableOn (fun s ↦ exp (-(s / c) ^ 2 / 2) * F s) (Ioi 0) := by
  have hg : Integrable (fun s : ℝ ↦ exp (-(1 / (2 * c ^ 2)) * s ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine hg.integrableOn.mono' ((by fun_prop : Measurable fun s : ℝ ↦ exp (-(s / c) ^ 2 / 2)).mul
    hF).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (hF0 s hs)]
  have e : exp (-(s / c) ^ 2 / 2) = exp (-(1 / (2 * c ^ 2)) * s ^ 2) := by
    congr 1
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (exp_pos _).le (hF1 s hs)

theorem millsDiffRatio_le {c : ℝ} (h0 : 0 < c) (h1 : c ≤ √(π / 2)) :
    millsDiffRatio c ≤ millsDiffRatio (√(π / 2)) := by
  set κ := √(π / 2)
  have hκ : 0 < κ := sqrt_pi_div_two_pos
  have hB0 : ∀ s, 0 < s → 0 < 1 - exp (-s) := fun s hs ↦ by
    have : exp (-s) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have hB1 : ∀ s, 0 < s → 1 - exp (-s) ≤ 1 := fun s _ ↦ by linarith [exp_pos (-s)]
  have hBm : Measurable (fun s : ℝ ↦ 1 - exp (-s)) := by fun_prop
  set ρ₁ : ℝ → ℝ := fun s ↦ exp (-(s / c) ^ 2 / 2) * (1 - exp (-s))
  set r : ℝ → ℝ := fun s ↦ exp (s ^ 2 * (1 / c ^ 2 - 1 / κ ^ 2) / 2)
  set D : ℝ → ℝ := fun s ↦ meanOneSubExp s / (1 - exp (-s))
  have hrρ : ∀ s, r s * ρ₁ s = exp (-(s / κ) ^ 2 / 2) * (1 - exp (-s)) := by
    intro s
    simp only [r, ρ₁]
    rw [← mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  have hDρ : ∀ s, 0 < s → D s * ρ₁ s = exp (-(s / c) ^ 2 / 2) * meanOneSubExp s := by
    intro s hs
    simp only [D, ρ₁]
    field_simp [(hB0 s hs).ne']
  have hDrρ : ∀ s, 0 < s → D s * (r s * ρ₁ s) = exp (-(s / κ) ^ 2 / 2) * meanOneSubExp s := by
    intro s hs
    rw [hrρ]
    simp only [D]
    field_simp [(hB0 s hs).ne']
  have hAi := fun (c' : ℝ) (hc' : 0 < c') ↦ integrableOn_gauss_scaled hc' measurable_meanOneSubExp
    (fun s hs ↦ meanOneSubExp_nonneg s hs.le) (fun s hs ↦ meanOneSubExp_le_one s hs.le)
  have hBi := fun (c' : ℝ) (hc' : 0 < c') ↦ integrableOn_gauss_scaled hc' hBm
    (fun s hs ↦ (hB0 s hs).le) hB1
  have hpos : ∀ c' : ℝ, 0 < c' → 0 < ∫ s in Ioi 0, exp (-(s / c') ^ 2 / 2) * (1 - exp (-s)) := by
    intro c' hc'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun s hs ↦ mul_nonneg (exp_pos _).le (hB0 s hs).le) (hBi c' hc')]
    have : Ioi (0 : ℝ) ⊆ Function.support (fun s ↦ exp (-(s / c') ^ 2 / 2) * (1 - exp (-s))) :=
      fun s hs ↦ (mul_pos (exp_pos _) (hB0 s hs)).ne'
    rw [inter_eq_right.2 this]
    simp
  have hmlr := mean_le_of_monotone_ratio (I := Ioi 0) (ρ₁ := ρ₁) (r := r) (D := D) measurableSet_Ioi
    (fun s hs ↦ mul_nonneg (exp_pos _).le (hB0 s hs).le)
    (fun s hs s' hs' hss' ↦ by
      simp only [r]
      apply exp_le_exp.2
      have hc2 : 1 / κ ^ 2 ≤ 1 / c ^ 2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ h0.le h1 2)
      have : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ (le_of_lt hs) hss' 2
      have : 0 ≤ 1 / c ^ 2 - 1 / κ ^ 2 := by linarith
      nlinarith)
    monotoneOn_meanOneSubExp_div (hBi c h0)
    (((hBi κ hκ).congr_fun (fun s _ ↦ (hrρ s).symm) measurableSet_Ioi))
    ((hAi c h0).congr_fun (fun s hs ↦ (hDρ s hs).symm) measurableSet_Ioi)
    ((hAi κ hκ).congr_fun (fun s hs ↦ (hDrρ s hs).symm) measurableSet_Ioi)
    (hpos c h0) (by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ hrρ s)]
      exact hpos κ hκ)
  rw [setIntegral_congr_fun measurableSet_Ioi hDρ,
    setIntegral_congr_fun measurableSet_Ioi hDrρ,
    setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ hrρ s)] at hmlr
  rw [millsDiffRatio_eq h0, millsDiffRatio_eq hκ]
  exact hmlr

theorem millsDiffRatio_sqrt_pi_div_two_lt : millsDiffRatio (√(π / 2)) < 1 / 1.482 := by
  set κ := √(π / 2)
  have hκ : 0 < κ := sqrt_pi_div_two_pos
  obtain ⟨hl, hu⟩ := sqrt_pi_div_two_bounds
  have hm := mills_sqrt_pi_div_two_lt
  have hk2 : κ ^ 2 = π / 2 := Real.sq_sqrt (by positivity)
  have hpi := pi_lt_d6
  have hnum : κ - ∫ z, mills (κ / κ * |z|) ∂gaussianReal 0 1 = κ - 1 / κ := by
    rw [div_self hκ.ne']
    simp only [one_mul]
    rw [integral_mills_abs]
  rw [millsDiffRatio, hnum, div_lt_div_iff₀ (by linarith) (by norm_num)]
  have h1 : 1 / κ = κ / κ ^ 2 := by field_simp
  rw [h1, hk2]
  have h2 : 0.482 * κ ^ 2 + 0.578 * κ - 1.482 < 0 := by nlinarith
  rw [hk2] at h2
  field_simp
  nlinarith

end B0049
