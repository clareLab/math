module

public import B0124.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def phi (t : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-t ^ 2 / 2)

theorem phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := (phi_pos t).le

theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp [phi]

theorem phi_eq_mul_exp (x y : ℝ) : phi y = phi x * exp ((x ^ 2 - y ^ 2) / 2) := by
  unfold phi
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem phi_le_phi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phi y ≤ phi x := by
  rw [phi_eq_mul_exp x y]
  have : exp ((x ^ 2 - y ^ 2) / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  nlinarith [phi_pos x]

theorem phi_le (t : ℝ) : phi t ≤ phi 0 := by
  rcases le_total 0 t with h | h
  · exact phi_le_phi le_rfl h
  · rw [← phi_neg t]
    exact phi_le_phi le_rfl (by linarith)

theorem phi_zero_le_half : phi 0 ≤ 1 / 2 := by
  unfold phi
  have h1 : (2 : ℝ) ≤ √(2 * π) := by
    have h4 : √((2 : ℝ) ^ 2) ≤ √(2 * π) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    rwa [Real.sqrt_sq (by norm_num)] at h4
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

theorem phi_le_half (t : ℝ) : phi t ≤ 1 / 2 := (phi_le t).trans phi_zero_le_half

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

theorem setIntegral_Ioi_comp_add (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in Ioi a, f (x + b) = ∫ x in Ioi (a + b), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x ↦ (Ioi (a + b)).indicator f x) b]
  congr 1
  ext x
  by_cases h : a < x
  · simp [indicator, h]
  · simp [indicator, h]

theorem gaussianReal_real_eq_setIntegral {S : Set ℝ} (hS : MeasurableSet S) :
    (gaussianReal 0 1).real S = ∫ x in S, phi x := by
  rw [← integral_indicator_one hS, integral_gaussianReal_eq, ← integral_indicator hS]
  congr 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem gaussianTail_eq (z : ℝ) : gaussianTail z = ∫ s in Ioi z, phi s :=
  gaussianReal_real_eq_setIntegral measurableSet_Ioi

theorem gaussianTail_eq_half_sub (z : ℝ) :
    gaussianTail z = 1 / 2 - ∫ s in (0 : ℝ)..z, phi s := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (μ := volume) (f := phi) (a := 0) (b := z)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_Ioi_phi_zero] at h
  rw [gaussianTail_eq]
  linarith

theorem hasDerivAt_gaussianTail (z : ℝ) : HasDerivAt gaussianTail (-phi z) z := by
  have h := (continuous_phi.integral_hasStrictDerivAt 0 z).hasDerivAt
  have h2 := h.const_sub (1 / 2)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact gaussianTail_eq_half_sub y

theorem continuous_gaussianTail : Continuous gaussianTail :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_gaussianTail z).continuousAt

theorem gaussianTail_nonneg (z : ℝ) : 0 ≤ gaussianTail z := by
  rw [gaussianTail_eq]
  exact setIntegral_nonneg measurableSet_Ioi fun s _ ↦ phi_nonneg s

theorem gaussianTail_le_one (z : ℝ) : gaussianTail z ≤ 1 := by
  rw [gaussianTail_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (ae_of_all _ phi_nonneg)

theorem antitone_gaussianTail : Antitone gaussianTail := by
  intro x y hxy
  rw [gaussianTail_eq, gaussianTail_eq]
  exact setIntegral_mono_set integrable_phi.integrableOn (ae_of_all _ phi_nonneg)
    (Eventually.of_forall (Ioi_subset_Ioi hxy))


theorem gaussianTail_le_phi_div {x : ℝ} (hx : 0 < x) : gaussianTail x ≤ phi x / x := by
  rw [gaussianTail_eq, ← integral_Ioi_mul_phi x, le_div_iff₀ hx, ← integral_mul_const]
  have hg : IntegrableOn (fun s ↦ s * phi s) (Ioi x) := by
    simpa using (integrable_pow_mul_phi 1).integrableOn
  refine setIntegral_mono_on (integrable_phi.mul_const x).integrableOn hg measurableSet_Ioi
    fun s hs ↦ ?_
  have := phi_nonneg s
  have hs' : x < s := hs
  nlinarith

theorem gaussianTail_le_half_div {x : ℝ} (hx : 0 < x) : gaussianTail x ≤ 1 / (2 * x) := by
  refine (gaussianTail_le_phi_div hx).trans ?_
  rw [div_le_div_iff₀ hx (by positivity)]
  nlinarith [phi_le_half x]

theorem tendsto_gaussianTail_atTop : Tendsto gaussianTail atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_phi_atTop
    (Eventually.of_forall gaussianTail_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (gaussianTail_le_phi_div (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [phi_nonneg x]

theorem nonneg_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt g (g' x) x) (hn : ∀ x ∈ Ici a, g' x ≤ 0)
    (hl : Tendsto g atTop (𝓝 0)) : ∀ x ∈ Ici a, 0 ≤ g x := by
  have hanti : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hd x (mem_Ici.2 (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hd x (mem_Ici.2 (le_of_lt hx))).deriv]
      exact hn x (mem_Ici.2 (le_of_lt hx))
  intro x hx
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hanti hx (mem_Ici.2 (le_trans hx hy)) hy

theorem phi_le_mul_gaussianTail {y : ℝ} (hy : 0 ≤ y) : phi y ≤ (1 + y) * gaussianTail y := by
  have h := nonneg_of_hasDerivAt_nonpos (g := fun x ↦ gaussianTail x - phi x / (1 + x))
    (g' := fun x ↦ -(x * phi x / (1 + x) ^ 2)) (a := 0) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) ?_ y hy
  · have : 0 < 1 + y := by linarith
    rw [sub_nonneg, div_le_iff₀ this] at h
    linarith
  · have hx' : (1 + x) ≠ 0 := by have := mem_Ici.1 hx; positivity
    have h1 := (hasDerivAt_gaussianTail x).sub
      ((hasDerivAt_phi x).div ((hasDerivAt_id' x).const_add 1) hx')
    convert h1 using 1
    field_simp
    ring
  · have := phi_pos x
    have h0 := mem_Ici.1 hx
    have : 0 ≤ x * phi x / (1 + x) ^ 2 := by positivity
    linarith
  · have h1 : Tendsto (fun x : ℝ ↦ phi x / (1 + x)) atTop (𝓝 0) := by
      have := tendsto_phi_atTop.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using this
    simpa using tendsto_gaussianTail_atTop.sub h1

theorem phi_div_le_two_mul_gaussianTail {x : ℝ} (hx : 1 ≤ x) :
    phi x / x ≤ 2 * gaussianTail x := by
  have h := phi_le_mul_gaussianTail (by linarith : (0 : ℝ) ≤ x)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [gaussianTail_nonneg x]

theorem gaussianTail_add_le {x y : ℝ} (hy : 0 ≤ y) :
    gaussianTail (x + y) ≤ exp (-(x * y)) * gaussianTail x := by
  rw [gaussianTail_eq, gaussianTail_eq, ← setIntegral_Ioi_comp_add, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (integrable_phi.const_mul _).integrableOn measurableSet_Ioi
    fun s hs ↦ ?_
  · exact (integrable_phi.comp_add_right y).integrableOn
  · have hs' : x < s := hs
    rw [phi_eq_mul_exp s (s + y), mul_comm]
    have : exp ((s ^ 2 - (s + y) ^ 2) / 2) ≤ exp (-(x * y)) :=
      exp_le_exp.2 (by nlinarith)
    exact mul_le_mul_of_nonneg_right this (phi_nonneg s)

theorem gaussianTail_sub_le {z δ : ℝ} (hδ : 0 ≤ δ) (hz : δ ≤ z) :
    gaussianTail (z - δ) - gaussianTail z ≤ δ * phi (z - δ) := by
  rw [gaussianTail_eq_half_sub, gaussianTail_eq_half_sub]
  have hi : IntervalIntegrable phi volume 0 (z - δ) := continuous_phi.intervalIntegrable _ _
  have hi2 : IntervalIntegrable phi volume (z - δ) z := continuous_phi.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi2]
  have h : ∫ s in (z - δ)..z, phi s ≤ ∫ _ in (z - δ)..z, phi (z - δ) := by
    refine intervalIntegral.integral_mono_on (by linarith) hi2 (by simp) fun s hs ↦ ?_
    exact phi_le_phi (by linarith) hs.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have : z - (z - δ) = δ := by ring
  rw [this] at h
  linarith

theorem gaussianReal_real_Iic (z : ℝ) : (gaussianReal 0 1).real (Iic z) = 1 - gaussianTail z := by
  have h := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Ioi (a := z))
  rw [compl_Ioi] at h
  rw [measureReal_def, h, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, gaussianTail, measureReal_def]

theorem gaussianReal_real_Ici (z : ℝ) : (gaussianReal 0 1).real (Ici z) = gaussianTail z := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_def, ← Ioi_ae_eq_Ici.measure_eq, ← measureReal_def, gaussianTail]

end B0124
