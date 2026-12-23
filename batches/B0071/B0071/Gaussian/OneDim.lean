module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def phi (t : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-t ^ 2 / 2)

theorem phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := (phi_pos t).le

theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp [phi]

theorem phi_le_phi_of_sq_le {s t : ℝ} (h : s ^ 2 ≤ t ^ 2) : phi t ≤ phi s := by
  unfold phi
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h' : exp (-t ^ 2 / 2) ≤ exp (-s ^ 2 / 2) := exp_le_exp.2 (by linarith)
  exact mul_le_mul_of_nonneg_left h' (by positivity)

theorem phi_le (t : ℝ) : phi t ≤ phi 0 := phi_le_phi_of_sq_le (by nlinarith [sq_nonneg t])

theorem phi_zero_eq : phi 0 = (√(2 * π))⁻¹ := by
  simp [phi]

theorem sq_two_mul_phi_zero : (2 * phi 0) ^ 2 = 2 / π := by
  rw [phi_zero_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem phi_zero_lt_half : phi 0 < 1 / 2 := by
  have h1 : (2 : ℝ) < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  rw [phi_zero_eq, inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

@[fun_prop]
theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

@[fun_prop]
theorem measurable_phi : Measurable phi := continuous_phi.measurable

theorem gaussianPDFReal_zero_one : gaussianPDFReal 0 1 = phi := by
  ext t
  simp [gaussianPDFReal, phi]

theorem integral_gaussianReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ∫ t, f t ∂gaussianReal 0 1 = ∫ t, phi t • f t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianPDFReal_zero_one]

theorem gaussianReal_real_eq (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, phi x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, gaussianPDFReal_zero_one,
    ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun s ↦ phi_nonneg s))]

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

theorem integrable_mul_phi : Integrable (fun x : ℝ ↦ x * phi x) := by
  simpa using integrable_pow_mul_phi 1

theorem integrable_phi_sq : Integrable (fun x : ℝ ↦ phi x ^ 2) := by
  refine (integrable_phi.const_mul (phi 0)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (phi_le x) (phi_nonneg x)

theorem tendsto_pow_mul_phi_atTop (j : ℕ) : Tendsto (fun s ↦ s ^ j * phi s) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).const_mul
    (exp (1 / 2) * (√(2 * π))⁻¹)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact mul_nonneg (pow_nonneg hs j) (phi_nonneg s)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [phi]
    have h1 : exp (-s ^ 2 / 2) ≤ exp (1 / 2) * exp (-s) := by
      rw [← exp_add]
      apply exp_le_exp.2
      nlinarith [sq_nonneg (s - 1)]
    have h2 : 0 ≤ (√(2 * π))⁻¹ * s ^ j := mul_nonneg (by positivity) (pow_nonneg hs j)
    calc s ^ j * ((√(2 * π))⁻¹ * exp (-s ^ 2 / 2))
        = (√(2 * π))⁻¹ * s ^ j * exp (-s ^ 2 / 2) := by ring
      _ ≤ (√(2 * π))⁻¹ * s ^ j * (exp (1 / 2) * exp (-s)) := mul_le_mul_of_nonneg_left h1 h2
      _ = exp (1 / 2) * (√(2 * π))⁻¹ * (s ^ j * exp (-s)) := by ring

theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_phi_atTop 0

theorem tendsto_mul_phi_atTop : Tendsto (fun s ↦ s * phi s) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_phi_atTop 1

theorem integral_Ioi_mul_phi (t : ℝ) : ∫ s in Ioi t, s * phi s = phi t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -phi s)
    (f' := fun s ↦ s * phi s) (a := t) (m := 0)
    (fun s _ ↦ by
      have h := (hasDerivAt_phi s).neg
      rw [neg_neg] at h
      exact h)
    integrable_mul_phi.integrableOn
    (by simpa using tendsto_phi_atTop.neg)
  rw [h]
  ring

theorem integral_phi : ∫ t, phi t = 1 := by
  have := integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero
  rwa [gaussianPDFReal_zero_one] at this

theorem integral_even {f : ℝ → ℝ} (hf : Integrable f) (heven : ∀ x, f (-x) = f x) :
    ∫ x, f x = 2 * ∫ x in Ioi 0, f x := by
  have hs : ∫ x in Iic 0, f x = ∫ x in Ioi 0, f x := by
    have := integral_comp_neg_Iic (f := f) 0
    simp only [neg_zero, heven] at this
    exact this
  rw [← intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn, hs]
  ring

theorem integral_Ioi_phi_zero : ∫ t in Ioi 0, phi t = 1 / 2 := by
  have h := integral_even integrable_phi phi_neg
  rw [integral_phi] at h
  linarith

noncomputable def normalTail (t : ℝ) : ℝ := ∫ s in Ioi t, phi s

theorem normalTail_eq (y : ℝ) : normalTail y = 1 / 2 - ∫ s in (0 : ℝ)..y, phi s := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (μ := volume) (f := phi) (a := 0) (b := y)
    integrable_phi.integrableOn integrable_phi.integrableOn
  rw [integral_Ioi_phi_zero] at h
  rw [normalTail]
  linarith

theorem hasDerivAt_normalTail (y : ℝ) : HasDerivAt normalTail (-phi y) y := by
  have h := (continuous_phi.integral_hasStrictDerivAt 0 y).hasDerivAt
  have h2 := h.const_sub (1 / 2)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  exact normalTail_eq z

@[fun_prop]
theorem continuous_normalTail : Continuous normalTail :=
  continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_normalTail y).continuousAt

theorem normalTail_nonneg (y : ℝ) : 0 ≤ normalTail y :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦ phi_nonneg s

theorem normalTail_le_one (y : ℝ) : normalTail y ≤ 1 := by
  rw [normalTail, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (ae_of_all _ phi_nonneg)

noncomputable def normalCdf (t : ℝ) : ℝ := normalTail (-t)

theorem hasDerivAt_normalCdf (t : ℝ) : HasDerivAt normalCdf (phi t) t := by
  have h := (hasDerivAt_normalTail (-t)).comp t (hasDerivAt_neg t)
  rw [phi_neg, mul_neg_one, neg_neg] at h
  exact h

@[fun_prop]
theorem continuous_normalCdf : Continuous normalCdf :=
  continuous_normalTail.comp continuous_neg

theorem normalCdf_nonneg (t : ℝ) : 0 ≤ normalCdf t := normalTail_nonneg _

theorem normalCdf_le_one (t : ℝ) : normalCdf t ≤ 1 := normalTail_le_one _

theorem normalCdf_neg (t : ℝ) : normalCdf (-t) = normalTail t := by
  show normalTail (-(-t)) = normalTail t
  rw [neg_neg]

noncomputable def gaussianPosPartMean (t : ℝ) : ℝ := phi t + t * normalCdf t

theorem hasDerivAt_gaussianPosPartMean (t : ℝ) :
    HasDerivAt gaussianPosPartMean (normalCdf t) t := by
  show HasDerivAt (fun s ↦ phi s + s * normalCdf s) _ t
  have h := (hasDerivAt_phi t).add ((hasDerivAt_id' t).mul (hasDerivAt_normalCdf t))
  convert h using 1
  ring

@[fun_prop]
theorem continuous_gaussianPosPartMean : Continuous gaussianPosPartMean := by
  unfold gaussianPosPartMean
  fun_prop

theorem integral_Ioi_sub_mul_phi (t a : ℝ) :
    ∫ x in Ioi t, (x - a) * phi x = phi t - a * normalTail t := by
  have h1 : ∀ x, (x - a) * phi x = x * phi x - a * phi x := fun x ↦ by ring
  simp_rw [h1]
  rw [integral_sub integrable_mul_phi.integrableOn (integrable_phi.const_mul a).integrableOn,
    integral_const_mul, integral_Ioi_mul_phi, normalTail]

theorem integral_Ioi_sq_mul_phi (a : ℝ) :
    ∫ t in Ioi a, t ^ 2 * phi t = a * phi a + normalTail a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -(s * phi s))
    (f' := fun s ↦ s ^ 2 * phi s - phi s) (a := a) (m := 0)
    (fun s _ ↦ by
      have := ((hasDerivAt_id' s).mul (hasDerivAt_phi s)).neg
      convert this using 1
      ring)
    ((integrable_pow_mul_phi 2).integrableOn.sub integrable_phi.integrableOn)
    (by simpa using tendsto_mul_phi_atTop.neg)
  rw [integral_sub (integrable_pow_mul_phi 2).integrableOn integrable_phi.integrableOn] at h
  rw [normalTail]
  linarith

theorem integral_Ioi_mul_sub_sq_mul_phi (t a : ℝ) :
    ∫ x in Ioi t, x * (x - a) ^ 2 * phi x =
      (t - a) ^ 2 * phi t + 2 * ∫ x in Ioi t, (x - a) * phi x := by
  have hi1 : Integrable (fun x ↦ x * (x - a) ^ 2 * phi x) := by
    have := ((integrable_pow_mul_phi 3).sub ((integrable_pow_mul_phi 2).const_mul (2 * a))).add
      ((integrable_pow_mul_phi 1).const_mul (a ^ 2))
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hi2 : Integrable (fun x ↦ (x - a) * phi x) := by
    refine (integrable_mul_phi.sub (integrable_phi.const_mul a)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hlim : Tendsto (fun s ↦ -((s - a) ^ 2 * phi s)) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_phi_atTop 2).sub
      ((tendsto_pow_mul_phi_atTop 1).const_mul (2 * a))).add
      ((tendsto_pow_mul_phi_atTop 0).const_mul (a ^ 2))
    simp only [mul_zero, sub_zero, add_zero] at this
    refine (this.neg.congr fun s ↦ ?_).trans (by simp)
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -((s - a) ^ 2 * phi s))
    (f' := fun s ↦ s * (s - a) ^ 2 * phi s - 2 * ((s - a) * phi s)) (a := t) (m := 0)
    (fun s _ ↦ by
      have h1 : HasDerivAt (fun s ↦ (s - a) ^ 2) (2 * (s - a)) s := by
        have h := ((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).sub_const a)
        have e : (fun s ↦ (s - a) ^ 2) = fun s ↦ (s - a) * (s - a) := funext fun s ↦ sq _
        rw [e]
        convert h using 1
        ring
      have := (h1.mul (hasDerivAt_phi s)).neg
      convert this using 1
      ring)
    (hi1.integrableOn.sub (hi2.const_mul 2).integrableOn) hlim
  rw [integral_sub hi1.integrableOn (hi2.const_mul 2).integrableOn, integral_const_mul] at h
  linarith

theorem max_affine_eq_indicator {u : ℝ} (hu : 0 < u) (c x : ℝ) :
    phi x * max (u * x + c) 0 =
      (Ioi (-(c / u))).indicator (fun x ↦ u * (x * phi x) + c * phi x) x := by
  by_cases hx : x ∈ Ioi (-(c / u))
  · rw [indicator_of_mem hx]
    have h : 0 < u * x + c := by
      have h1 : -(c / u) < x := hx
      have h2 : -c < u * x := by
        have := mul_lt_mul_of_pos_left h1 hu
        rwa [mul_neg, mul_div_cancel₀ _ hu.ne'] at this
      linarith
    rw [max_eq_left h.le]
    ring
  · rw [indicator_of_notMem hx]
    have h : u * x + c ≤ 0 := by
      have h1 : x ≤ -(c / u) := not_lt.1 hx
      have := mul_le_mul_of_nonneg_left h1 hu.le
      rw [mul_neg, mul_div_cancel₀ _ hu.ne'] at this
      linarith
    rw [max_eq_right h, mul_zero]

theorem integral_max_affine {u : ℝ} (hu : 0 < u) (c : ℝ) :
    ∫ x, max (u * x + c) 0 ∂gaussianReal 0 1 = u * gaussianPosPartMean (c / u) := by
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  simp_rw [max_affine_eq_indicator hu c]
  rw [integral_indicator measurableSet_Ioi,
    integral_add (integrable_mul_phi.const_mul u).integrableOn
      (integrable_phi.const_mul c).integrableOn,
    integral_const_mul, integral_const_mul, integral_Ioi_mul_phi, phi_neg]
  rw [gaussianPosPartMean, normalCdf]
  change u * phi (c / u) + c * normalTail (-(c / u)) = _
  field_simp

theorem gaussianPosPartMean_nonneg (t : ℝ) : 0 ≤ gaussianPosPartMean t := by
  have h := integral_max_affine one_pos t
  rw [div_one, one_mul] at h
  rw [← h]
  exact integral_nonneg fun x ↦ le_max_right _ _

theorem abs_gaussianPosPartMean_le (t : ℝ) : |gaussianPosPartMean t| ≤ phi 0 + |t| := by
  rw [abs_of_nonneg (gaussianPosPartMean_nonneg t), gaussianPosPartMean]
  have h1 : t * normalCdf t ≤ |t| := by
    calc t * normalCdf t ≤ |t| * normalCdf t :=
          mul_le_mul_of_nonneg_right (le_abs_self t) (normalCdf_nonneg t)
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (normalCdf_le_one t) (abs_nonneg t)
      _ = |t| := mul_one _
  linarith [phi_le t]

theorem gaussianReal_real_Ioo_ge {a b c : ℝ} (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, x ^ 2 ≤ c ^ 2) :
    (b - a) * phi c ≤ (gaussianReal 0 1).real (Ioo a b) := by
  rw [gaussianReal_real_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
    (continuous_phi.intervalIntegrable a b) (fun x hx ↦ phi_le_phi_of_sq_le (hc x hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

theorem gaussianReal_real_Ioo_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Ioo a b) ≤ phi 0 * (b - a) := by
  rw [gaussianReal_real_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_mono_on hab (continuous_phi.intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume)) (fun x _ ↦ phi_le x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem integral_abs_gaussianReal : ∫ x, |x| ∂gaussianReal 0 1 = 2 * phi 0 := by
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have hi : Integrable (fun x : ℝ ↦ phi x * |x|) := by
    refine integrable_mul_phi.abs.congr (ae_of_all _ fun x ↦ ?_)
    simp only [abs_mul, abs_of_nonneg (phi_nonneg x)]
    ring
  rw [integral_even hi (fun x ↦ by rw [phi_neg, abs_neg])]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ x * phi x)
    (fun x hx ↦ by simp only; rw [abs_of_pos (mem_Ioi.1 hx)]; ring), integral_Ioi_mul_phi]

theorem integral_Ioc_sq_sub_one_mul_phi {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Ioc 0 r, (x ^ 2 - 1) * phi x = -(r * phi r) := by
  rw [← intervalIntegral.integral_of_le hr]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (f := fun s ↦ -(s * phi s)) (f' := fun s ↦ (s ^ 2 - 1) * phi s)
    (fun s _ ↦ by
      have := ((hasDerivAt_id' s).mul (hasDerivAt_phi s)).neg
      convert this using 1
      ring)
    (((integrable_pow_mul_phi 2).sub integrable_phi).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply]; ring)).intervalIntegrable
  rw [h]
  simp

theorem integral_Ioi_sq_sub_one_mul_phi_sq (r : ℝ) :
    ∫ x in Ioi r, (x ^ 2 - 1) * phi x ^ 2 =
      r * phi r ^ 2 / 2 - (∫ x in Ioi r, phi x ^ 2) / 2 := by
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2 * phi x ^ 2) := by
    refine ((integrable_pow_mul_phi 2).const_mul (phi 0)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (phi_le x) (mul_nonneg (sq_nonneg x) (phi_nonneg x))
    nlinarith [this]
  have hi : Integrable (fun x : ℝ ↦ (x ^ 2 - 1) * phi x ^ 2) := by
    refine (hi2.sub integrable_phi_sq).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hlim : Tendsto (fun s ↦ -(s * phi s ^ 2) / 2) atTop (𝓝 0) := by
    have := (tendsto_mul_phi_atTop.mul tendsto_phi_atTop).neg.div_const 2
    simp only [mul_zero, neg_zero, zero_div] at this
    refine this.congr fun s ↦ ?_
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s ↦ -(s * phi s ^ 2) / 2)
    (f' := fun s ↦ (s ^ 2 - 1) * phi s ^ 2 + phi s ^ 2 / 2) (a := r) (m := 0)
    (fun s _ ↦ by
      have h := ((((hasDerivAt_id' s).mul (hasDerivAt_phi s)).mul
        (hasDerivAt_phi s)).neg).div_const 2
      have e : (fun s ↦ -(s * phi s ^ 2) / 2) = fun s ↦ -(s * phi s * phi s) / 2 :=
        funext fun s ↦ by ring
      rw [e]
      convert h using 1
      simp only [Pi.mul_apply]
      ring)
    (hi.integrableOn.add (integrable_phi_sq.div_const 2).integrableOn) hlim
  rw [integral_add hi.integrableOn (integrable_phi_sq.div_const 2).integrableOn,
    integral_div] at h
  linarith

theorem integral_phi_max_abs_mul_sq_sub_one_neg {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, phi (max |x| r) * (x ^ 2 - 1) ∂gaussianReal 0 1 < 0 := by
  rw [integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have hb : ∀ x, |phi x * (phi (max |x| r) * (x ^ 2 - 1))| ≤ phi 0 * (x ^ 2 * phi x + phi x) := by
    intro x
    rw [abs_mul, abs_mul, abs_of_nonneg (phi_nonneg x), abs_of_nonneg (phi_nonneg _)]
    have h1 : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x]
    have h2 := phi_le (max |x| r)
    have h3 : phi (max |x| r) * |x ^ 2 - 1| ≤ phi 0 * (x ^ 2 + 1) :=
      mul_le_mul h2 h1 (abs_nonneg _) (phi_nonneg 0)
    nlinarith [phi_nonneg x, phi_nonneg 0]
  have hi : Integrable (fun x ↦ phi x * (phi (max |x| r) * (x ^ 2 - 1))) := by
    refine (((integrable_pow_mul_phi 2).add integrable_phi).const_mul (phi 0)).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hb x
  rw [integral_even hi (fun x ↦ by rw [phi_neg, abs_neg, neg_sq])]
  rw [← Ioc_union_Ioi_eq_Ioi hr, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hi.integrableOn hi.integrableOn]
  have e1 : ∫ x in Ioc 0 r, phi x * (phi (max |x| r) * (x ^ 2 - 1)) =
      phi r * ∫ x in Ioc 0 r, (x ^ 2 - 1) * phi x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have : max |x| r = r := by
      rw [abs_of_pos hx.1]
      exact max_eq_right hx.2
    simp only [this]
    ring
  have e2 : ∫ x in Ioi r, phi x * (phi (max |x| r) * (x ^ 2 - 1)) =
      ∫ x in Ioi r, (x ^ 2 - 1) * phi x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have : max |x| r = x := by
      have hx' : r < x := hx
      rw [abs_of_pos (by linarith)]
      exact max_eq_left hx'.le
    simp only [this]
    ring
  rw [e1, e2, integral_Ioc_sq_sub_one_mul_phi hr, integral_Ioi_sq_sub_one_mul_phi_sq]
  have hpos : 0 < ∫ x in Ioi r, phi x ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      integrable_phi_sq.integrableOn]
    have : Function.support (fun x ↦ phi x ^ 2) = univ := by
      ext t
      simp [(phi_pos t).ne']
    rw [this, univ_inter]
    simp
  have : 0 ≤ r * phi r ^ 2 := by positivity
  nlinarith [phi_nonneg r]

end B0071
