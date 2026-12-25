module

public import B0070.Normal.Bivariate
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0124

open B0070

open MeasureTheory Real Set Filter Topology Interval Metric

noncomputable def bivariateNormalPDF (ρ x y : ℝ) : ℝ :=
  exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) / (2 * π * √(1 - ρ ^ 2))

noncomputable def upperOrthantProbability (ρ x y : ℝ) : ℝ :=
  ∫ t in Ioi x, phi t * (1 - normalCdf ((y - ρ * t) / √(1 - ρ ^ 2)))

theorem bivariateNormalPDF_self (ρ z : ℝ) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    bivariateNormalPDF ρ z z = bivariateNormalDensity ρ z := by
  have h1 := one_add_pos_of_mem hρ
  have h2 := one_sub_sq_pos hρ
  rw [bivariateNormalPDF, bivariateNormalDensity]
  congr 2
  field_simp
  ring

theorem bivariateNormalPDF_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    0 < bivariateNormalPDF ρ x y := by
  have := Real.sqrt_pos.2 (one_sub_sq_pos hρ)
  unfold bivariateNormalPDF
  positivity

theorem bivariateNormalPDF_comm (ρ x y : ℝ) :
    bivariateNormalPDF ρ x y = bivariateNormalPDF ρ y x := by
  unfold bivariateNormalPDF
  rw [show x ^ 2 - 2 * ρ * x * y + y ^ 2 = y ^ 2 - 2 * ρ * y * x + x ^ 2 by ring]

theorem bivariateNormalPDF_neg (ρ x y : ℝ) :
    bivariateNormalPDF ρ (-x) (-y) = bivariateNormalPDF ρ x y := by
  unfold bivariateNormalPDF
  rw [show (-x) ^ 2 - 2 * ρ * -x * -y + (-y) ^ 2 = x ^ 2 - 2 * ρ * x * y + y ^ 2 by ring]

theorem bivariateNormalPDF_neg_right (ρ x : ℝ) :
    bivariateNormalPDF ρ x (-x) = bivariateNormalPDF (-ρ) x x := by
  unfold bivariateNormalPDF
  rw [show x ^ 2 - 2 * ρ * x * -x + (-x) ^ 2 = x ^ 2 - 2 * -ρ * x * x + x ^ 2 by ring, neg_sq]

theorem bivariateNormalPDF_le {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    bivariateNormalPDF ρ x y ≤ 1 / (2 * π * √(1 - ρ ^ 2)) := by
  have h2 := one_sub_sq_pos hρ
  have hs := Real.sqrt_pos.2 h2
  unfold bivariateNormalPDF
  gcongr
  rw [exp_le_one_iff]
  have h3 : 0 ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
    nlinarith [sq_nonneg (x - ρ * y), mul_nonneg h2.le (sq_nonneg y)]
  have : 0 ≤ (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by positivity
  rw [neg_div]
  linarith

theorem phi_mul_phi_eq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (t y : ℝ) :
    phi t * phi ((y - a * t) / √(1 - a ^ 2)) =
      exp (-y ^ 2 / 2) / (2 * π) * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))) := by
  have h2 := one_sub_sq_pos ha
  have hs2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h2.le
  have hpi : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have he : exp (-t ^ 2 / 2) * exp (-((y - a * t) / √(1 - a ^ 2)) ^ 2 / 2) =
      exp (-y ^ 2 / 2) * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))) := by
    rw [← exp_add, ← exp_add, div_pow, hs2]
    congr 1
    field_simp
    ring
  unfold phi
  calc (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) * ((√(2 * π))⁻¹ *
        exp (-((y - a * t) / √(1 - a ^ 2)) ^ 2 / 2))
      = (√(2 * π) ^ 2)⁻¹ * (exp (-t ^ 2 / 2) *
        exp (-((y - a * t) / √(1 - a ^ 2)) ^ 2 / 2)) := by ring
    _ = exp (-y ^ 2 / 2) / (2 * π) * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))) := by
      rw [he, hpi]
      ring

theorem phi_mul_phi_eq_bivariateNormalPDF {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    phi x * phi ((y - a * x) / √(1 - a ^ 2)) = √(1 - a ^ 2) * bivariateNormalPDF a x y := by
  have h2 := one_sub_sq_pos ha
  have hs := Real.sqrt_pos.2 h2
  have he : exp (-y ^ 2 / 2) * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2))) =
      exp (-(x ^ 2 - 2 * a * x * y + y ^ 2) / (2 * (1 - a ^ 2))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [phi_mul_phi_eq ha, bivariateNormalPDF]
  have := hs.ne'
  calc exp (-y ^ 2 / 2) / (2 * π) * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2)))
      = (exp (-y ^ 2 / 2) * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2)))) / (2 * π) := by ring
    _ = _ := by
      rw [he]
      field_simp

theorem hasDerivAt_correlated_argument {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (t y : ℝ) :
    HasDerivAt (fun a ↦ (y - a * t) / √(1 - a ^ 2))
      ((a * y - t) / ((1 - a ^ 2) * √(1 - a ^ 2))) a := by
  have h2 := one_sub_sq_pos ha
  have hs := Real.sqrt_pos.2 h2
  have hs2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h2.le
  have hnum : HasDerivAt (fun a ↦ y - a * t) (-t) a := by
    simpa using ((hasDerivAt_id a).mul_const t).const_sub y
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-(2 * a)) a := by
    have := (hasDerivAt_pow 2 a).const_sub 1
    convert this using 1
    push_cast
    ring
  have h := hnum.div (hd.sqrt h2.ne') hs.ne'
  convert h using 1
  rw [hs2]
  field_simp
  ring_nf
  rw [hs2]
  ring

theorem hasDerivAt_one_sub_normalCdf_correlated {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (t y : ℝ) :
    HasDerivAt (fun a ↦ 1 - normalCdf ((y - a * t) / √(1 - a ^ 2)))
      (-(phi ((y - a * t) / √(1 - a ^ 2)) * ((a * y - t) / ((1 - a ^ 2) * √(1 - a ^ 2))))) a :=
  ((hasDerivAt_normalCdf _).comp a (hasDerivAt_correlated_argument ha t y)).const_sub 1

theorem continuous_upperOrthant_integrand (ρ y : ℝ) :
    Continuous fun t ↦ phi t * (1 - normalCdf ((y - ρ * t) / √(1 - ρ ^ 2))) :=
  continuous_phi.mul (continuous_const.sub (continuous_normalCdf.comp (by fun_prop)))

theorem abs_upperOrthant_integrand_le (ρ y t : ℝ) :
    |phi t * (1 - normalCdf ((y - ρ * t) / √(1 - ρ ^ 2)))| ≤ phi t := by
  have h1 := normalCdf_le_one ((y - ρ * t) / √(1 - ρ ^ 2))
  have := normalCdf_nonneg ((y - ρ * t) / √(1 - ρ ^ 2))
  rw [abs_mul, abs_of_nonneg (phi_nonneg t), abs_of_nonneg (by linarith)]
  nlinarith [phi_nonneg t]

theorem integrable_upperOrthant_integrand (ρ y : ℝ) :
    Integrable fun t ↦ phi t * (1 - normalCdf ((y - ρ * t) / √(1 - ρ ^ 2))) :=
  integrable_phi.mono' (continuous_upperOrthant_integrand ρ y).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact abs_upperOrthant_integrand_le ρ y t)

theorem upperOrthantProbability_nonneg (ρ x y : ℝ) : 0 ≤ upperOrthantProbability ρ x y :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (phi_nonneg t) (by linarith [normalCdf_le_one ((y - ρ * t) / √(1 - ρ ^ 2))])

theorem upperOrthantProbability_le_one (ρ x y : ℝ) : upperOrthantProbability ρ x y ≤ 1 := by
  have h : upperOrthantProbability ρ x y ≤ ∫ t in Ioi x, phi t :=
    integral_mono (integrable_upperOrthant_integrand ρ y).integrableOn
      integrable_phi.integrableOn fun t ↦
        (le_abs_self _).trans (abs_upperOrthant_integrand_le ρ y t)
  rw [integral_Ioi_phi] at h
  linarith [normalCdf_nonneg x]

theorem integrable_abs_mul_phi_add (c : ℝ) : Integrable fun t ↦ phi t * (|t| + c) := by
  have h1 : Integrable fun t ↦ |t * phi t| := by simpa using (integrable_pow_mul_phi 1).abs
  have h2 := (integrable_phi.const_mul c)
  refine (h1.add h2).congr (ae_of_all _ fun t ↦ ?_)
  simp only [Pi.add_apply, abs_mul, abs_of_nonneg (phi_nonneg t)]
  ring

theorem integral_Ioi_upperOrthant_derivative {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (x y : ℝ)
    (hint : IntegrableOn (fun t ↦ phi t *
      (-(phi ((y - a * t) / √(1 - a ^ 2)) * ((a * y - t) / ((1 - a ^ 2) * √(1 - a ^ 2))))))
      (Ioi x)) :
    ∫ t in Ioi x, phi t *
      (-(phi ((y - a * t) / √(1 - a ^ 2)) * ((a * y - t) / ((1 - a ^ 2) * √(1 - a ^ 2))))) =
      bivariateNormalPDF a x y := by
  have h2 := one_sub_sq_pos ha
  have hs := Real.sqrt_pos.2 h2
  set s := √(1 - a ^ 2) with hsdef
  set C := exp (-y ^ 2 / 2) / (2 * π)
  have hpt : ∀ t, phi t * (-(phi ((y - a * t) / s) * ((a * y - t) / ((1 - a ^ 2) * s)))) =
      C * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))) * ((t - a * y) / ((1 - a ^ 2) * s)) := by
    intro t
    rw [← phi_mul_phi_eq ha t y]
    ring
  simp_rw [hpt] at hint ⊢
  have hderiv : ∀ t ∈ Ici x, HasDerivAt
      (fun t ↦ -(C / s) * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))))
      (C * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2))) * ((t - a * y) / ((1 - a ^ 2) * s))) t := by
    intro t _
    have h1 : HasDerivAt (fun t ↦ -(t - a * y) ^ 2 / (2 * (1 - a ^ 2)))
        (-(2 * (t - a * y)) / (2 * (1 - a ^ 2))) t := by
      have := (((hasDerivAt_id t).sub_const (a * y)).pow 2).neg.div_const (2 * (1 - a ^ 2))
      convert this using 1 <;> simp
    have := (h1.exp).const_mul (-(C / s))
    convert this using 1
    field_simp
  have hlim : Tendsto (fun t ↦ -(C / s) * exp (-(t - a * y) ^ 2 / (2 * (1 - a ^ 2)))) atTop
      (𝓝 0) := by
    have h3 : Tendsto (fun t ↦ (t - a * y) ^ 2 / (2 * (1 - a ^ 2))) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right _ _ tendsto_id)).atTop_div_const (by positivity)
    have h4 := (tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul (-(C / s))
    rw [mul_zero] at h4
    refine h4.congr fun t ↦ ?_
    simp only [Function.comp, neg_div]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, zero_sub, bivariateNormalPDF]
  have he : C * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2))) =
      exp (-(x ^ 2 - 2 * a * x * y + y ^ 2) / (2 * (1 - a ^ 2))) / (2 * π) := by
    simp only [C]
    rw [div_mul_eq_mul_div, ← exp_add]
    congr 2
    field_simp
    ring
  calc -(-(C / s) * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2))))
      = C * exp (-(x - a * y) ^ 2 / (2 * (1 - a ^ 2))) / s := by ring
    _ = _ := by rw [he, hsdef]; field_simp

theorem hasDerivAt_upperOrthantProbability {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    HasDerivAt (fun a ↦ upperOrthantProbability a x y) (bivariateNormalPDF ρ x y) ρ := by
  set r₁ := (1 + |ρ|) / 2 with hr₁
  have hρa := abs_lt.2 ⟨hρ.1, hρ.2⟩
  have hr1 : r₁ < 1 := by rw [hr₁]; linarith
  have hr0 : |ρ| < r₁ := by rw [hr₁]; linarith
  set ε := r₁ - |ρ| with hε
  have hεpos : 0 < ε := by linarith
  have hball : ∀ a ∈ ball ρ ε, a ∈ Ioo (-1 : ℝ) 1 ∧ a ^ 2 ≤ r₁ ^ 2 := by
    intro a ha
    rw [mem_ball, Real.dist_eq] at ha
    have h1 : |a| ≤ r₁ := by
      have := abs_sub_abs_le_abs_sub a ρ
      linarith
    refine ⟨⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩, ?_⟩
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) h1 2
  have hr1sq : 0 < 1 - r₁ ^ 2 := by nlinarith [abs_nonneg ρ]
  set s₁ := √(1 - r₁ ^ 2) with hs₁
  have hs₁pos : 0 < s₁ := Real.sqrt_pos.2 hr1sq
  set F' : ℝ → ℝ → ℝ := fun a t ↦ phi t *
    (-(phi ((y - a * t) / √(1 - a ^ 2)) * ((a * y - t) / ((1 - a ^ 2) * √(1 - a ^ 2)))))
  have hbound : ∀ t, ∀ a ∈ ball ρ ε, ‖F' a t‖ ≤ phi t * ((|t| + |y|) / ((1 - r₁ ^ 2) * s₁)) := by
    intro t a ha
    obtain ⟨ha1, ha2⟩ := hball a ha
    have hsa : s₁ ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 - r₁ ^ 2 ≤ 1 - a ^ 2 := by linarith
    simp only [F', Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (phi_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (phi_nonneg t)
    have hp : phi ((y - a * t) / √(1 - a ^ 2)) ≤ 1 := (phi_le _).trans
      (phi_zero_le_half.trans (by norm_num))
    have hnum : |a * y - t| ≤ |t| + |y| := by
      have := abs_sub (a * y) t
      have : |a * y| ≤ |y| := by
        rw [abs_mul]
        nlinarith [abs_nonneg y, abs_lt.2 ⟨ha1.1, ha1.2⟩]
      linarith
    have hpos : (0 : ℝ) < (1 - a ^ 2) * √(1 - a ^ 2) := by
      have := Real.sqrt_pos.2 (one_sub_sq_pos ha1)
      have := one_sub_sq_pos ha1
      positivity
    rw [abs_div, abs_of_pos hpos]
    have hden : (1 - r₁ ^ 2) * s₁ ≤ (1 - a ^ 2) * √(1 - a ^ 2) :=
      mul_le_mul h1 hsa hs₁pos.le (by linarith)
    have hq : |a * y - t| / ((1 - a ^ 2) * √(1 - a ^ 2)) ≤ (|t| + |y|) / ((1 - r₁ ^ 2) * s₁) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hq0 : 0 ≤ |a * y - t| / ((1 - a ^ 2) * √(1 - a ^ 2)) := by positivity
    calc phi ((y - a * t) / √(1 - a ^ 2)) * (|a * y - t| / ((1 - a ^ 2) * √(1 - a ^ 2)))
        ≤ 1 * (|a * y - t| / ((1 - a ^ 2) * √(1 - a ^ 2))) :=
          mul_le_mul_of_nonneg_right hp hq0
      _ ≤ (|t| + |y|) / ((1 - r₁ ^ 2) * s₁) := by rw [one_mul]; exact hq
  have hbi : Integrable (fun t ↦ phi t * ((|t| + |y|) / ((1 - r₁ ^ 2) * s₁)))
      (volume.restrict (Ioi x)) := by
    have := (integrable_abs_mul_phi_add |y|).div_const ((1 - r₁ ^ 2) * s₁)
    refine this.integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi x))
    (F := fun a t ↦ phi t * (1 - normalCdf ((y - a * t) / √(1 - a ^ 2)))) (F' := F')
    (x₀ := ρ) (ball_mem_nhds ρ hεpos) (Eventually.of_forall fun a ↦
      (continuous_upperOrthant_integrand a y).aestronglyMeasurable)
    ((integrable_phi.mono' (continuous_upperOrthant_integrand ρ y).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs]; exact abs_upperOrthant_integrand_le ρ y t)).integrableOn)
    (by
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_phi.mul (((continuous_phi.comp (by fun_prop)).mul
        (by fun_prop)).neg))
    (ae_of_all _ fun t a ha ↦ hbound t a ha) hbi
    (ae_of_all _ fun t a ha ↦ by
      have := (hasDerivAt_one_sub_normalCdf_correlated (hball a ha).1 t y).const_mul (phi t)
      exact this)
  obtain ⟨hint, hd⟩ := hmain
  have hval := integral_Ioi_upperOrthant_derivative hρ x y hint
  unfold upperOrthantProbability
  rw [← hval]
  exact hd

theorem upperOrthantProbability_zero (x y : ℝ) :
    upperOrthantProbability 0 x y = (1 - normalCdf x) * (1 - normalCdf y) := by
  unfold upperOrthantProbability
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_one, div_one]
  rw [integral_mul_const, integral_Ioi_phi]

theorem continuousOn_bivariateNormalPDF (x y : ℝ) :
    ContinuousOn (fun a ↦ bivariateNormalPDF a x y) (Ioo (-1) 1) := by
  unfold bivariateNormalPDF
  refine ContinuousOn.div (ContinuousOn.rexp (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun a ha ↦ by nlinarith [one_sub_sq_pos ha])) (by fun_prop) fun a ha ↦ ?_
  have := Real.sqrt_pos.2 (one_sub_sq_pos ha)
  positivity

theorem upperOrthantProbability_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    upperOrthantProbability ρ x y =
      (1 - normalCdf x) * (1 - normalCdf y) + ∫ a in (0 : ℝ)..ρ, bivariateNormalPDF a x y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a ↦ upperOrthantProbability a x y)
    (fun a ha ↦ hasDerivAt_upperOrthantProbability (uIcc_subset_Ioo hρ ha) x y)
    ((continuousOn_bivariateNormalPDF x y).mono (uIcc_subset_Ioo hρ)).intervalIntegrable,
    upperOrthantProbability_zero]
  ring

theorem bivariateNormalDensity_neg (r z : ℝ) :
    bivariateNormalDensity r (-z) = bivariateNormalDensity r z := by
  simp [bivariateNormalDensity]

theorem upperOrthantProbability_self {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (b : ℝ) :
    upperOrthantProbability ρ b b = halfSpaceNoiseStability ρ (1 - normalCdf b) := by
  have hp : 1 - normalCdf b ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [normalCdf_lt_one b], by linarith [normalCdf_pos b]⟩
  have hQ : normalQuantile (1 - normalCdf b) = -b := by
    rw [← normalCdf_neg, normalQuantile_normalCdf]
  rw [upperOrthantProbability_eq hρ, halfSpaceNoiseStability_of_mem hp, bivariateNormalCdf,
    normalCdf_normalQuantile hp, hQ, sq]
  congr 1
  refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [bivariateNormalDensity_neg, bivariateNormalPDF_self a b (uIcc_subset_Ioo hρ ha)]

theorem upperOrthantProbability_comm {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    upperOrthantProbability ρ x y = upperOrthantProbability ρ y x := by
  rw [upperOrthantProbability_eq hρ, upperOrthantProbability_eq hρ, mul_comm (1 - normalCdf x)]
  congr 1
  exact intervalIntegral.integral_congr fun a _ ↦ bivariateNormalPDF_comm a x y

theorem sub_upperOrthantProbability_neg {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (b : ℝ) :
    1 - normalCdf b - upperOrthantProbability r b (-b) = upperOrthantProbability (-r) b b := by
  have hr' : -r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [upperOrthantProbability_eq hr, upperOrthantProbability_eq hr', normalCdf_neg]
  have h : ∫ a in (0 : ℝ)..r, bivariateNormalPDF a b (-b) =
      -∫ a in (0 : ℝ)..-r, bivariateNormalPDF a b b := by
    have e : ∫ a in (0 : ℝ)..r, bivariateNormalPDF a b (-b) =
        ∫ a in (0 : ℝ)..r, bivariateNormalPDF (-a) b b :=
      intervalIntegral.integral_congr fun a _ ↦ bivariateNormalPDF_neg_right a b
    rw [e, intervalIntegral.integral_comp_neg (fun a ↦ bivariateNormalPDF a b b), neg_zero,
      intervalIntegral.integral_symm]
  rw [h]
  ring

theorem hasDerivAt_upperOrthantProbability_left (ρ x y : ℝ) :
    HasDerivAt (fun x ↦ upperOrthantProbability ρ x y)
      (-(phi x * (1 - normalCdf ((y - ρ * x) / √(1 - ρ ^ 2))))) x := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ,
      g = fun t ↦ phi t * (1 - normalCdf ((y - ρ * t) / √(1 - ρ ^ 2))) := ⟨_, rfl⟩
  have hg : Continuous g := by rw [hgdef]; exact continuous_upperOrthant_integrand ρ y
  have hi : Integrable g := by rw [hgdef]; exact integrable_upperOrthant_integrand ρ y
  have heq : (fun x ↦ upperOrthantProbability ρ x y) =
      fun x ↦ (∫ t, g t) - (∫ t in Iic 0, g t) - ∫ t in (0 : ℝ)..x, g t := by
    ext x
    have h1 := intervalIntegral.integral_Iic_add_Ioi (f := g) (μ := volume) (b := x)
      hi.integrableOn hi.integrableOn
    have h2 := intervalIntegral.integral_Iic_sub_Iic (f := g) (μ := volume) (a := 0) (b := x)
      hi.integrableOn hi.integrableOn
    have h3 : upperOrthantProbability ρ x y = ∫ t in Ioi x, g t := by rw [hgdef]; rfl
    linarith
  have hd := (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub
    ((∫ t, g t) - ∫ t in Iic 0, g t)
  rw [heq]
  convert hd using 1
  rw [hgdef]

theorem hasDerivAt_upperOrthantProbability_right {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    HasDerivAt (fun y ↦ upperOrthantProbability ρ x y)
      (-(phi y * (1 - normalCdf ((x - ρ * y) / √(1 - ρ ^ 2))))) y := by
  have h : (fun y ↦ upperOrthantProbability ρ x y) = fun y ↦ upperOrthantProbability ρ y x :=
    funext fun y ↦ upperOrthantProbability_comm hρ x y
  rw [h]
  exact hasDerivAt_upperOrthantProbability_left ρ y x

theorem hasStrictFDerivAt_upperOrthantProbability_pair (ρ : ℝ) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (z : ℝ × ℝ) :
    HasStrictFDerivAt (fun z : ℝ × ℝ ↦ upperOrthantProbability ρ z.1 z.2)
      ((-(phi z.1 * (1 - normalCdf ((z.2 - ρ * z.1) / √(1 - ρ ^ 2))))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(phi z.2 * (1 - normalCdf ((z.1 - ρ * z.2) / √(1 - ρ ^ 2))))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  refine (hasStrictFDerivAt_uncurry_coprod (u := z)
    (f := fun x y ↦ upperOrthantProbability ρ x y)
    (f₁ := fun x y ↦ (-(phi x * (1 - normalCdf ((y - ρ * x) / √(1 - ρ ^ 2))))) •
      (1 : ℝ →L[ℝ] ℝ))
    (f₂ := fun x y ↦ (-(phi y * (1 - normalCdf ((x - ρ * y) / √(1 - ρ ^ 2))))) •
      (1 : ℝ →L[ℝ] ℝ)) ?_ ?_ ?_ ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun v ↦ ?_
    have := (hasDerivAt_upperOrthantProbability_left ρ v.1 v.2).hasFDerivAt
    exact this.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])
  · refine Eventually.of_forall fun v ↦ ?_
    have := (hasDerivAt_upperOrthantProbability_right hρ v.1 v.2).hasFDerivAt
    exact this.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])
  · refine ContinuousAt.smul ?_ continuousAt_const
    exact ((continuous_phi.comp continuous_fst).mul (continuous_const.sub
      (continuous_normalCdf.comp ((continuous_snd.sub (continuous_const.mul
        continuous_fst)).div_const _)))).neg.continuousAt
  · refine ContinuousAt.smul ?_ continuousAt_const
    exact ((continuous_phi.comp continuous_snd).mul (continuous_const.sub
      (continuous_normalCdf.comp ((continuous_fst.sub (continuous_const.mul
        continuous_snd)).div_const _)))).neg.continuousAt
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [Function.HasUncurry.uncurry]

theorem continuous_upperOrthantProbability_pair {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Continuous fun z : ℝ × ℝ ↦ upperOrthantProbability ρ z.1 z.2 :=
  continuous_iff_continuousAt.2 fun z ↦
    (hasStrictFDerivAt_upperOrthantProbability_pair ρ hρ z).hasFDerivAt.continuousAt

theorem continuousAt_bivariateNormalPDF {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ bivariateNormalPDF p.1 p.2.1 p.2.2) p := by
  have h2 := one_sub_sq_pos hp
  have hs := Real.sqrt_pos.2 h2
  unfold bivariateNormalPDF
  refine ContinuousAt.div (ContinuousAt.rexp (ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_pos two_pos h2).ne')) (by fun_prop) (mul_pos (by positivity) hs).ne'

theorem continuousAt_upperOrthant_partial {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
      -(phi p.2.1 * (1 - normalCdf ((p.2.2 - p.1 * p.2.1) / √(1 - p.1 ^ 2))))) p := by
  have hs := (Real.sqrt_pos.2 (one_sub_sq_pos hp)).ne'
  refine ContinuousAt.neg (ContinuousAt.mul (continuous_phi.continuousAt.comp (by fun_prop))
    (continuousAt_const.sub (continuous_normalCdf.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) hs))))

theorem continuousAt_upperOrthant_partial' {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
      -(phi p.2.2 * (1 - normalCdf ((p.2.1 - p.1 * p.2.2) / √(1 - p.1 ^ 2))))) p := by
  have hs := (Real.sqrt_pos.2 (one_sub_sq_pos hp)).ne'
  refine ContinuousAt.neg (ContinuousAt.mul (continuous_phi.continuousAt.comp (by fun_prop))
    (continuousAt_const.sub (continuous_normalCdf.continuousAt.comp
      (ContinuousAt.div (by fun_prop) (by fun_prop) hs))))

theorem hasStrictFDerivAt_upperOrthantProbability {p : ℝ × ℝ × ℝ}
    (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ ↦ upperOrthantProbability p.1 p.2.1 p.2.2)
      ((bivariateNormalPDF p.1 p.2.1 p.2.2 • (1 : ℝ →L[ℝ] ℝ)).coprod
        ((-(phi p.2.1 * (1 - normalCdf ((p.2.2 - p.1 * p.2.1) / √(1 - p.1 ^ 2))))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(phi p.2.2 * (1 - normalCdf ((p.2.1 - p.1 * p.2.2) / √(1 - p.1 ^ 2))))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hU : ∀ᶠ v in 𝓝 p, v.1 ∈ Ioo (-1 : ℝ) 1 :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
  refine hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun ρ z ↦ upperOrthantProbability ρ z.1 z.2)
    (f₁ := fun ρ z ↦ bivariateNormalPDF ρ z.1 z.2 • (1 : ℝ →L[ℝ] ℝ))
    (f₂ := fun ρ z ↦ (-(phi z.1 * (1 - normalCdf ((z.2 - ρ * z.1) / √(1 - ρ ^ 2))))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(phi z.2 * (1 - normalCdf ((z.1 - ρ * z.2) / √(1 - ρ ^ 2))))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with v hv
    have := (hasDerivAt_upperOrthantProbability hv v.2.1 v.2.2).hasFDerivAt
    exact this.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])
  · filter_upwards [hU] with v hv
    exact (hasStrictFDerivAt_upperOrthantProbability_pair v.1 hv v.2).hasFDerivAt
  · exact (continuousAt_bivariateNormalPDF hp).smul continuousAt_const
  · exact ((continuousAt_upperOrthant_partial hp).smul continuousAt_const).add
      ((continuousAt_upperOrthant_partial' hp).smul continuousAt_const)

theorem continuousAt_upperOrthantProbability {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ upperOrthantProbability p.1 p.2.1 p.2.2) p :=
  (hasStrictFDerivAt_upperOrthantProbability hp).hasFDerivAt.continuousAt

theorem hasDerivAt_upperOrthantProbability_comp {α κ μ : ℝ → ℝ} {α' κ' μ' t : ℝ}
    (hα : HasDerivAt α α' t) (hκ : HasDerivAt κ κ' t) (hμ : HasDerivAt μ μ' t)
    (hα1 : α t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ upperOrthantProbability (α s) (κ s) (μ s))
      (bivariateNormalPDF (α t) (κ t) (μ t) * α' +
        -(phi (κ t) * (1 - normalCdf ((μ t - α t * κ t) / √(1 - α t ^ 2)))) * κ' +
        -(phi (μ t) * (1 - normalCdf ((κ t - α t * μ t) / √(1 - α t ^ 2)))) * μ') t := by
  have h := (hasStrictFDerivAt_upperOrthantProbability (p := (α t, κ t, μ t))
    hα1).hasFDerivAt.comp_hasDerivAt t (hα.prodMk (hκ.prodMk hμ))
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, add_apply, smul_apply, one_apply_eq_self,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

end B0124
