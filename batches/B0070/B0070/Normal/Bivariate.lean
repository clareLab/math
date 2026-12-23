module

public import B0070.Normal.Quantile
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace B0070

open MeasureTheory Real Set Filter Topology Interval

noncomputable def bivariateNormalDensity (r z : ℝ) : ℝ :=
  exp (-z ^ 2 / (1 + r)) / (2 * π * √(1 - r ^ 2))

noncomputable def bivariateNormalCdf (a z : ℝ) : ℝ :=
  normalCdf z ^ 2 + ∫ r in (0 : ℝ)..a, bivariateNormalDensity r z

theorem one_add_pos_of_mem {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < 1 + r := by
  linarith [hr.1]

theorem bivariateNormalDensity_pos {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    0 < bivariateNormalDensity r z := by
  have := Real.sqrt_pos.2 (one_sub_sq_pos hr)
  unfold bivariateNormalDensity
  positivity

theorem bivariateNormalDensity_le {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    bivariateNormalDensity a z ≤ 1 / (2 * π * √(1 - a ^ 2)) := by
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos ha)
  unfold bivariateNormalDensity
  gcongr
  rw [exp_le_one_iff, neg_div]
  have := one_add_pos_of_mem ha
  have : 0 ≤ z ^ 2 / (1 + a) := by positivity
  linarith

theorem continuous_bivariateNormalDensity_right {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Continuous (bivariateNormalDensity a) := by
  have h1 := one_add_pos_of_mem ha
  unfold bivariateNormalDensity
  refine Continuous.div_const (Continuous.rexp (Continuous.div_const (by fun_prop) _)) _

theorem continuousAt_bivariateNormalDensity {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦ bivariateNormalDensity p.1 p.2) p := by
  have h1 := one_add_pos_of_mem hp
  have h2 := Real.sqrt_pos.2 (one_sub_sq_pos hp)
  unfold bivariateNormalDensity
  refine ContinuousAt.div ?_ ?_ (by positivity)
  · refine ContinuousAt.rexp (ContinuousAt.div (by fun_prop) (by fun_prop) h1.ne')
  · exact (continuous_const.mul ((continuous_const.sub (continuous_fst.pow 2)).sqrt)).continuousAt

theorem continuousOn_bivariateNormalDensity (z : ℝ) :
    ContinuousOn (fun r ↦ bivariateNormalDensity r z) (Ioo (-1) 1) := fun r hr ↦
  ((continuousAt_bivariateNormalDensity (p := (r, z)) hr).comp (f := fun r ↦ (r, z))
    (by fun_prop)).continuousWithinAt

theorem uIcc_subset_Ioo {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : uIcc 0 a ⊆ Ioo (-1) 1 := by
  intro r hr
  rcases le_total 0 a with h | h
  · rw [uIcc_of_le h] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2, ha.2]⟩
  · rw [uIcc_of_ge h] at hr
    exact ⟨by linarith [hr.1, ha.1], by linarith [hr.2]⟩

theorem sq_le_sq_of_mem_uIcc {a r : ℝ} (hr : r ∈ uIcc 0 a) : r ^ 2 ≤ a ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [uIcc_of_le h] at hr
    nlinarith [hr.1, hr.2]
  · rw [uIcc_of_ge h] at hr
    nlinarith [hr.1, hr.2]

theorem intervalIntegrable_bivariateNormalDensity {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    IntervalIntegrable (fun r ↦ bivariateNormalDensity r z) volume 0 a :=
  ((continuousOn_bivariateNormalDensity z).mono (uIcc_subset_Ioo ha)).intervalIntegrable

theorem hasDerivAt_bivariateNormalCdf_left {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    HasDerivAt (fun a ↦ bivariateNormalCdf a z) (bivariateNormalDensity a z) a := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_bivariateNormalDensity ha z)
    ((continuousOn_bivariateNormalDensity z).stronglyMeasurableAtFilter isOpen_Ioo a ha)
    ((continuousOn_bivariateNormalDensity z).continuousAt (isOpen_Ioo.mem_nhds ha))
  exact h.const_add _

theorem hasDerivAt_bivariateNormalDensity_right (r z : ℝ) :
    HasDerivAt (fun z ↦ bivariateNormalDensity r z)
      (bivariateNormalDensity r z * (-(2 * z) / (1 + r))) z := by
  unfold bivariateNormalDensity
  have h1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (1 + r)) (-(2 * z) / (1 + r)) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const (1 + r)
    convert this using 1
    push_cast
    ring
  have := h1.exp.div_const (2 * π * √(1 - r ^ 2))
  convert this using 1
  ring

theorem hasDerivAt_sqrt_one_sub_sq_div_one_add {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun r ↦ √(1 - r ^ 2) / (1 + r)) (-(1 / (√(1 - r ^ 2) * (1 + r)))) r := by
  have h1 := one_add_pos_of_mem hr
  have h2 := one_sub_sq_pos hr
  have hs := Real.sqrt_pos.2 h2
  have hd := hasDerivAt_const_sub_sq 1 r
  have h3 := (hd.sqrt h2.ne').div ((hasDerivAt_id' r).const_add 1) h1.ne'
  convert h3 using 1
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h2.le
  field_simp
  nlinarith [hsq]

theorem phi_mul_phi_sqrt_one_sub_sq_div_one_add {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    phi z * phi (√(1 - r ^ 2) / (1 + r) * z) = exp (-z ^ 2 / (1 + r)) / (2 * π) := by
  have h1 := one_add_pos_of_mem hr
  have h2 := one_sub_sq_pos hr
  unfold phi
  have hpi : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h2.le
  have hpi' : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have he : exp (-z ^ 2 / 2) * exp (-(√(1 - r ^ 2) / (1 + r) * z) ^ 2 / 2) =
      exp (-z ^ 2 / (1 + r)) := by
    rw [← exp_add]
    congr 1
    rw [mul_pow, div_pow, hsq]
    field_simp
    ring
  calc (√(2 * π))⁻¹ * exp (-z ^ 2 / 2) * ((√(2 * π))⁻¹ *
        exp (-(√(1 - r ^ 2) / (1 + r) * z) ^ 2 / 2))
      = (√(2 * π) ^ 2)⁻¹ * (exp (-z ^ 2 / 2) *
        exp (-(√(1 - r ^ 2) / (1 + r) * z) ^ 2 / 2)) := by ring
    _ = exp (-z ^ 2 / (1 + r)) / (2 * π) := by rw [he, hpi]; ring

theorem bivariateNormalDensity_eq {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    bivariateNormalDensity r z =
      phi z * phi (√(1 - r ^ 2) / (1 + r) * z) / √(1 - r ^ 2) := by
  rw [phi_mul_phi_sqrt_one_sub_sq_div_one_add hr, bivariateNormalDensity]
  have := Real.sqrt_pos.2 (one_sub_sq_pos hr)
  field_simp

theorem intervalIntegrable_deriv_bivariateNormalDensity {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (z : ℝ) : IntervalIntegrable (fun r ↦ bivariateNormalDensity r z * (-(2 * z) / (1 + r)))
      volume 0 a := by
  refine ContinuousOn.intervalIntegrable fun r hr ↦ ?_
  have hr' := uIcc_subset_Ioo ha hr
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact (continuousOn_bivariateNormalDensity z).continuousAt (isOpen_Ioo.mem_nhds hr')
  · exact continuousAt_const.div (by fun_prop) (one_add_pos_of_mem hr').ne'

theorem integral_deriv_bivariateNormalDensity {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    ∫ r in (0 : ℝ)..a, bivariateNormalDensity r z * (-(2 * z) / (1 + r)) =
      2 * phi z * (normalCdf (√(1 - a ^ 2) / (1 + a) * z) - normalCdf z) := by
  have hderiv : ∀ r ∈ uIcc 0 a, HasDerivAt (fun r ↦ 2 * phi z *
      normalCdf (√(1 - r ^ 2) / (1 + r) * z)) (bivariateNormalDensity r z *
      (-(2 * z) / (1 + r))) r := by
    intro r hr
    have hr' := uIcc_subset_Ioo ha hr
    have h1 := one_add_pos_of_mem hr'
    have hs := Real.sqrt_pos.2 (one_sub_sq_pos hr')
    have h := ((hasDerivAt_normalCdf _).comp r
      ((hasDerivAt_sqrt_one_sub_sq_div_one_add hr').mul_const z)).const_mul (2 * phi z)
    convert h using 1
    · rfl
    rw [bivariateNormalDensity_eq hr']
    field_simp
  have hint := intervalIntegrable_deriv_bivariateNormalDensity ha z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
    add_zero, div_one, one_mul]
  ring

theorem hasDerivAt_bivariateNormalCdf_right {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ bivariateNormalCdf a z)
      (2 * phi z₀ * normalCdf (√(1 - a ^ 2) / (1 + a) * z₀)) z₀ := by
  set m := min (1 + a) 1 with hm
  have hm0 : 0 < m := lt_min (one_add_pos_of_mem ha) one_pos
  have hsa := Real.sqrt_pos.2 (one_sub_sq_pos ha)
  set C := 1 / (2 * π * √(1 - a ^ 2)) * (2 * (|z₀| + 1) / m)
  have hmr : ∀ r ∈ Ι (0 : ℝ) a, m ≤ 1 + r := by
    intro r hr
    have hr' := uIcc_subset_Ioo ha (uIoc_subset_uIcc hr)
    rcases le_total 0 a with h | h
    · rw [uIoc_of_le h] at hr
      exact (min_le_right _ _).trans (by linarith [hr.1])
    · rw [uIoc_of_ge h] at hr
      exact (min_le_left _ _).trans (by linarith [hr.1])
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := a) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z r ↦ bivariateNormalDensity r z)
    (F' := fun z r ↦ bivariateNormalDensity r z * (-(2 * z) / (1 + r)))
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (intervalIntegrable_bivariateNormalDensity ha z).def'.1)
    (intervalIntegrable_bivariateNormalDensity ha z₀) ?_ ?_ intervalIntegrable_const ?_
  · unfold bivariateNormalCdf
    have h2 := ((hasDerivAt_normalCdf z₀).pow 2).add key.2
    convert h2 using 1
    rw [integral_deriv_bivariateNormalDensity ha]
    norm_num
    ring
  · exact (intervalIntegrable_deriv_bivariateNormalDensity ha z₀).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun r hr z hz ↦ ?_
    have hr' := uIcc_subset_Ioo ha (uIoc_subset_uIcc hr)
    have h1 := one_add_pos_of_mem hr'
    have hmr' := hmr r hr
    have hz' : |z| ≤ |z₀| + 1 := by
      have := Metric.mem_ball.1 hz
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub z z₀
      linarith
    have hd : bivariateNormalDensity r z ≤ 1 / (2 * π * √(1 - a ^ 2)) := by
      have hra : 1 - a ^ 2 ≤ 1 - r ^ 2 := by
        linarith [sq_le_sq_of_mem_uIcc (uIoc_subset_uIcc hr)]
      have hs : √(1 - a ^ 2) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt hra
      calc bivariateNormalDensity r z ≤ 1 / (2 * π * √(1 - r ^ 2)) :=
            bivariateNormalDensity_le hr' z
        _ ≤ 1 / (2 * π * √(1 - a ^ 2)) := by gcongr
    have hd0 := (bivariateNormalDensity_pos hr' z).le
    rw [norm_mul, Real.norm_of_nonneg hd0, norm_div, norm_neg, Real.norm_of_nonneg h1.le,
      norm_mul, Real.norm_two, Real.norm_eq_abs]
    have : 2 * |z| / (1 + r) ≤ 2 * (|z₀| + 1) / m := by
      rw [div_le_div_iff₀ h1 hm0]
      nlinarith [abs_nonneg z]
    exact mul_le_mul hd this (by positivity) (by positivity)
  · exact Eventually.of_forall fun r _ z _ ↦ hasDerivAt_bivariateNormalDensity_right r z

theorem continuousAt_sqrt_one_sub_sq_div_one_add {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (fun a ↦ √(1 - a ^ 2) / (1 + a)) a :=
  (hasDerivAt_sqrt_one_sub_sq_div_one_add ha).continuousAt

theorem hasStrictFDerivAt_bivariateNormalCdf {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    HasStrictFDerivAt (fun p : ℝ × ℝ ↦ bivariateNormalCdf p.1 p.2)
      ((bivariateNormalDensity p.1 p.2 • (1 : ℝ →L[ℝ] ℝ)).coprod
        ((2 * phi p.2 * normalCdf (√(1 - p.1 ^ 2) / (1 + p.1) * p.2)) •
          (1 : ℝ →L[ℝ] ℝ))) p := by
  have hU : ∀ᶠ v in 𝓝 p, v.1 ∈ Ioo (-1 : ℝ) 1 :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds hp
  refine hasStrictFDerivAt_uncurry_coprod (u := p) (f := bivariateNormalCdf)
    (f₁ := fun a z ↦ bivariateNormalDensity a z • (1 : ℝ →L[ℝ] ℝ))
    (f₂ := fun a z ↦ (2 * phi z * normalCdf (√(1 - a ^ 2) / (1 + a) * z)) •
      (1 : ℝ →L[ℝ] ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with v hv
    have := (hasDerivAt_bivariateNormalCdf_left hv v.2).hasFDerivAt
    exact this.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])
  · filter_upwards [hU] with v hv
    have := (hasDerivAt_bivariateNormalCdf_right hv v.2).hasFDerivAt
    exact this.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry])
  · exact (continuousAt_bivariateNormalDensity hp).smul continuousAt_const
  · refine ContinuousAt.smul ?_ continuousAt_const
    have h1 : ContinuousAt (fun v : ℝ × ℝ ↦ √(1 - v.1 ^ 2) / (1 + v.1)) p :=
      (continuousAt_sqrt_one_sub_sq_div_one_add hp).comp continuousAt_fst
    exact (continuousAt_const.mul (continuous_phi.continuousAt.comp continuousAt_snd)).mul
      (continuous_normalCdf.continuousAt.comp (h1.mul continuousAt_snd))

noncomputable def halfSpaceNoiseStability (a q : ℝ) : ℝ :=
  if q ≤ 0 then 0 else if 1 ≤ q then 1 else bivariateNormalCdf a (normalQuantile q)

theorem halfSpaceNoiseStability_of_mem {q : ℝ} (hq : q ∈ Ioo 0 1) (a : ℝ) :
    halfSpaceNoiseStability a q = bivariateNormalCdf a (normalQuantile q) := by
  rw [halfSpaceNoiseStability, ite_eq_right (not_le.2 hq.1), ite_eq_right (not_le.2 hq.2)]

theorem halfSpaceNoiseStability_of_nonpos {q : ℝ} (hq : q ≤ 0) (a : ℝ) :
    halfSpaceNoiseStability a q = 0 := by
  rw [halfSpaceNoiseStability, ite_eq_left hq]

theorem halfSpaceNoiseStability_of_one_le {q : ℝ} (hq : 1 ≤ q) (a : ℝ) :
    halfSpaceNoiseStability a q = 1 := by
  rw [halfSpaceNoiseStability, ite_eq_right (by linarith), ite_eq_left hq]

theorem hasDerivAt_halfSpaceNoiseStability_comp {α κ : ℝ → ℝ} {α' κ' t : ℝ}
    (hα : HasDerivAt α α' t) (hκ : HasDerivAt κ κ' t) (hα1 : α t ∈ Ioo (-1 : ℝ) 1)
    (hκ1 : κ t ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ halfSpaceNoiseStability (α s) (κ s))
      (bivariateNormalDensity (α t) (normalQuantile (κ t)) * α' +
        2 * normalCdf (√(1 - α t ^ 2) / (1 + α t) * normalQuantile (κ t)) * κ') t := by
  have hQ := (hasDerivAt_normalQuantile hκ1).comp t hκ
  have hF := (hasStrictFDerivAt_bivariateNormalCdf (p := (α t, normalQuantile (κ t)))
    hα1).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hα hQ)
  have hev : (fun s ↦ halfSpaceNoiseStability (α s) (κ s)) =ᶠ[𝓝 t]
      ((fun p : ℝ × ℝ ↦ bivariateNormalCdf p.1 p.2) ∘
        fun s ↦ (α s, (normalQuantile ∘ κ) s)) := by
    filter_upwards [hκ.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hκ1)] with s hs
    exact halfSpaceNoiseStability_of_mem hs _
  refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
  have := phi_pos (normalQuantile (κ t))
  simp only [ContinuousLinearMap.coprod_apply, smul_apply,
    one_apply_eq_self, smul_eq_mul]
  field_simp

theorem hasDerivAt_halfSpaceNoiseStability_right {a q : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hq : q ∈ Ioo 0 1) :
    HasDerivAt (halfSpaceNoiseStability a)
      (2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q)) q := by
  have h := hasDerivAt_halfSpaceNoiseStability_comp (hasDerivAt_const q a) (hasDerivAt_id q)
    ha hq
  simpa using h

theorem hasDerivAt_deriv_halfSpaceNoiseStability {a q : ℝ} (hq : q ∈ Ioo 0 1) :
    HasDerivAt (fun q ↦ 2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q))
      (2 * (√(1 - a ^ 2) / (1 + a)) * phi (√(1 - a ^ 2) / (1 + a) * normalQuantile q) /
        phi (normalQuantile q)) q := by
  have h := ((hasDerivAt_normalCdf _).comp q
    ((hasDerivAt_normalQuantile hq).const_mul (√(1 - a ^ 2) / (1 + a)))).const_mul 2
  convert h using 1
  simp only [Function.comp]
  field_simp

theorem continuousAt_halfSpaceNoiseStability {p : ℝ × ℝ} (hp1 : p.1 ∈ Ioo (-1 : ℝ) 1)
    (hp2 : p.2 ∈ Ioo 0 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦ halfSpaceNoiseStability p.1 p.2) p := by
  have hev : (fun p : ℝ × ℝ ↦ halfSpaceNoiseStability p.1 p.2) =ᶠ[𝓝 p]
      ((fun p : ℝ × ℝ ↦ bivariateNormalCdf p.1 p.2) ∘
        fun p : ℝ × ℝ ↦ (p.1, normalQuantile p.2)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp2] with v hv
    exact halfSpaceNoiseStability_of_mem hv _
  refine ContinuousAt.congr ?_ hev.symm
  refine ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (p.1, normalQuantile p.2))
    (hasStrictFDerivAt_bivariateNormalCdf (p := (p.1, normalQuantile p.2))
      hp1).hasFDerivAt.continuousAt ?_
  exact continuousAt_fst.prodMk ((continuousAt_normalQuantile hp2).comp continuousAt_snd)

theorem halfSpaceNoiseStability_zero {q : ℝ} (hq : q ∈ Icc 0 1) :
    halfSpaceNoiseStability 0 q = q ^ 2 := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h, halfSpaceNoiseStability_of_nonpos le_rfl]
    ring
  rcases eq_or_lt_of_le hq.2 with h' | h'
  · rw [h', halfSpaceNoiseStability_of_one_le le_rfl]
    ring
  rw [halfSpaceNoiseStability_of_mem ⟨h, h'⟩, bivariateNormalCdf, normalCdf_normalQuantile ⟨h, h'⟩,
    intervalIntegral.integral_same, add_zero]

theorem abs_bivariateNormalCdf_sub_le {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    |bivariateNormalCdf a z - normalCdf z ^ 2| ≤
      √(2 * π) / (2 * π * √(1 - a ^ 2)) * |a| * phi z := by
  rw [bivariateNormalCdf, add_sub_cancel_left]
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos ha)
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := a) (f := fun r ↦ bivariateNormalDensity r z)
    (C := √(2 * π) / (2 * π * √(1 - a ^ 2)) * phi z) fun r hr ↦ ?_
  · rw [Real.norm_eq_abs, sub_zero] at h
    linarith
  · have hr' := uIcc_subset_Ioo ha (uIoc_subset_uIcc hr)
    have h1 := one_add_pos_of_mem hr'
    have h2 : r < 1 := hr'.2
    rw [Real.norm_of_nonneg (bivariateNormalDensity_pos hr' z).le, bivariateNormalDensity]
    have hra : 1 - a ^ 2 ≤ 1 - r ^ 2 := by
      linarith [sq_le_sq_of_mem_uIcc (uIoc_subset_uIcc hr)]
    have hsr : √(1 - a ^ 2) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt hra
    have he : exp (-z ^ 2 / (1 + r)) ≤ √(2 * π) * phi z := by
      unfold phi
      rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
      apply exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg z) h1 (by linarith)
    calc exp (-z ^ 2 / (1 + r)) / (2 * π * √(1 - r ^ 2))
        ≤ √(2 * π) * phi z / (2 * π * √(1 - a ^ 2)) := by
          exact div_le_div₀ (mul_nonneg hpi.le (phi_nonneg z)) he (by positivity) (by gcongr)
      _ = √(2 * π) / (2 * π * √(1 - a ^ 2)) * phi z := by ring

theorem tendsto_phi_atBot : Tendsto phi atBot (𝓝 0) := by
  have := tendsto_phi_atTop.comp tendsto_neg_atBot_atTop
  refine this.congr fun z ↦ ?_
  simp [phi_neg]

theorem tendsto_bivariateNormalCdf_sub_sq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {l : Filter ℝ}
    (hl : Tendsto phi l (𝓝 0)) :
    Tendsto (fun z ↦ bivariateNormalCdf a z - normalCdf z ^ 2) l (𝓝 0) := by
  have h := hl.const_mul (√(2 * π) / (2 * π * √(1 - a ^ 2)) * |a|)
  rw [mul_zero] at h
  exact squeeze_zero_norm (fun z ↦ abs_bivariateNormalCdf_sub_le ha z) h

theorem tendsto_bivariateNormalCdf_atBot {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (bivariateNormalCdf a) atBot (𝓝 0) := by
  have h1 : Tendsto (fun z ↦ normalCdf z ^ 2) atBot (𝓝 0) := by
    simpa using tendsto_normalCdf_atBot.pow 2
  simpa using (tendsto_bivariateNormalCdf_sub_sq ha tendsto_phi_atBot).add h1

theorem tendsto_bivariateNormalCdf_atTop {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (bivariateNormalCdf a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun z ↦ normalCdf z ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_normalCdf_atTop.pow 2
  simpa using (tendsto_bivariateNormalCdf_sub_sq ha tendsto_phi_atTop).add h1

theorem monotone_bivariateNormalCdf {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Monotone (bivariateNormalCdf a) :=
  monotone_of_deriv_nonneg (fun z ↦ (hasDerivAt_bivariateNormalCdf_right ha z).differentiableAt)
    fun z ↦ by
      rw [(hasDerivAt_bivariateNormalCdf_right ha z).deriv]
      have := phi_nonneg z
      have := normalCdf_nonneg (√(1 - a ^ 2) / (1 + a) * z)
      positivity

theorem bivariateNormalCdf_nonneg {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    0 ≤ bivariateNormalCdf a z :=
  (monotone_bivariateNormalCdf ha).le_of_tendsto (tendsto_bivariateNormalCdf_atBot ha) z

theorem bivariateNormalCdf_le_one {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    bivariateNormalCdf a z ≤ 1 :=
  (monotone_bivariateNormalCdf ha).ge_of_tendsto (tendsto_bivariateNormalCdf_atTop ha) z

theorem monotone_two_mul_normalCdf_sub_bivariateNormalCdf {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Monotone (fun z ↦ 2 * normalCdf z - bivariateNormalCdf a z) := by
  have hd : ∀ z, HasDerivAt (fun z ↦ 2 * normalCdf z - bivariateNormalCdf a z)
      (2 * phi z - 2 * phi z * normalCdf (√(1 - a ^ 2) / (1 + a) * z)) z := fun z ↦
    ((hasDerivAt_normalCdf z).const_mul 2).sub (hasDerivAt_bivariateNormalCdf_right ha z)
  refine monotone_of_deriv_nonneg (fun z ↦ (hd z).differentiableAt) fun z ↦ ?_
  rw [(hd z).deriv]
  have := phi_nonneg z
  have := normalCdf_le_one (√(1 - a ^ 2) / (1 + a) * z)
  nlinarith

theorem bivariateNormalCdf_le_two_mul {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    bivariateNormalCdf a z ≤ 2 * normalCdf z := by
  have hl : Tendsto (fun z ↦ 2 * normalCdf z - bivariateNormalCdf a z) atBot (𝓝 0) := by
    simpa using (tendsto_normalCdf_atBot.const_mul 2).sub (tendsto_bivariateNormalCdf_atBot ha)
  linarith [(monotone_two_mul_normalCdf_sub_bivariateNormalCdf ha).le_of_tendsto hl z]

theorem one_sub_bivariateNormalCdf_le {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (z : ℝ) :
    1 - bivariateNormalCdf a z ≤ 2 * (1 - normalCdf z) := by
  have hl := (tendsto_normalCdf_atTop.const_mul 2).sub (tendsto_bivariateNormalCdf_atTop ha)
  linarith [(monotone_two_mul_normalCdf_sub_bivariateNormalCdf ha).ge_of_tendsto hl z]

theorem halfSpaceNoiseStability_nonneg {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (q : ℝ) :
    0 ≤ halfSpaceNoiseStability a q := by
  unfold halfSpaceNoiseStability
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact bivariateNormalCdf_nonneg ha _

theorem halfSpaceNoiseStability_le_one {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (q : ℝ) :
    halfSpaceNoiseStability a q ≤ 1 := by
  unfold halfSpaceNoiseStability
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact bivariateNormalCdf_le_one ha _

theorem abs_halfSpaceNoiseStability_le {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (q : ℝ) :
    |halfSpaceNoiseStability a q| ≤ 2 * |q| := by
  rw [abs_of_nonneg (halfSpaceNoiseStability_nonneg ha q)]
  unfold halfSpaceNoiseStability
  split_ifs with h1 h2
  · positivity
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · have h := bivariateNormalCdf_le_two_mul ha (normalQuantile q)
    rw [normalCdf_normalQuantile ⟨not_le.1 h1, not_le.1 h2⟩] at h
    rw [abs_of_nonneg (by linarith [not_le.1 h1])]
    exact h

theorem abs_one_sub_halfSpaceNoiseStability_le {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (q : ℝ) :
    |1 - halfSpaceNoiseStability a q| ≤ 2 * |1 - q| := by
  rw [abs_of_nonneg (by linarith [halfSpaceNoiseStability_le_one ha q])]
  unfold halfSpaceNoiseStability
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · simp
  · have h := one_sub_bivariateNormalCdf_le ha (normalQuantile q)
    rw [normalCdf_normalQuantile ⟨not_le.1 h1, not_le.1 h2⟩] at h
    rw [abs_of_nonneg (by linarith [not_le.1 h2])]
    exact h

theorem continuous_halfSpaceNoiseStability {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Continuous (halfSpaceNoiseStability a) := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  rcases lt_trichotomy q 0 with h | h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with p hp
    exact (halfSpaceNoiseStability_of_nonpos (le_of_lt hp) a).symm
  · rw [h]
    have h0 : halfSpaceNoiseStability a 0 = 0 := halfSpaceNoiseStability_of_nonpos le_rfl a
    rw [ContinuousAt, h0]
    have h2 : Tendsto (fun q : ℝ ↦ 2 * |q|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul 2)
    exact squeeze_zero_norm (fun q ↦ abs_halfSpaceNoiseStability_le ha q) h2
  rcases lt_trichotomy q 1 with h' | h' | h'
  · exact (hasDerivAt_halfSpaceNoiseStability_right ha ⟨h, h'⟩).continuousAt
  · rw [h']
    have h1 : halfSpaceNoiseStability a 1 = 1 := halfSpaceNoiseStability_of_one_le le_rfl a
    rw [ContinuousAt, h1]
    have h2 : Tendsto (fun q : ℝ ↦ 2 * |1 - q|) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ ↦ 2 * |1 - q|) := by fun_prop
      have := hc.tendsto 1
      simpa using this
    have h3 : Tendsto (fun q ↦ 1 - halfSpaceNoiseStability a q) (𝓝 1) (𝓝 0) :=
      squeeze_zero_norm (fun q ↦ abs_one_sub_halfSpaceNoiseStability_le ha q) h2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h'] with p hp
    exact (halfSpaceNoiseStability_of_one_le (le_of_lt hp) a).symm

end B0070
