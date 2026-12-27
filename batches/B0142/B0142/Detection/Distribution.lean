module

public import B0142.Detection.Mixture
public import B0142.OneDim.Normal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def cdfDifference (a h x : ℝ) : ℝ :=
  normalCDF x - 2⁻¹ * (normalCDF (x - (h + a)) + normalCDF (x - (h - a)))

theorem normalPDF_sub_eq (m x : ℝ) :
    normalPDF (x - m) = normalPDF x * exp (m * x - m ^ 2 / 2) := by
  unfold normalPDF
  rw [mul_assoc, ← exp_add]
  ring_nf

theorem normalPDF_mul_mixtureDensity (a h x : ℝ) :
    normalPDF x * mixtureDensity a h x =
      2⁻¹ * (normalPDF (x - (h + a)) + normalPDF (x - (h - a))) := by
  rw [normalPDF_sub_eq, normalPDF_sub_eq, mixtureDensity]
  ring

theorem continuous_mixtureDensity (a h : ℝ) : Continuous (mixtureDensity a h) := by
  unfold mixtureDensity
  fun_prop

theorem hasDerivAt_cdfDifference (a h x : ℝ) :
    HasDerivAt (cdfDifference a h) (normalPDF x * (1 - mixtureDensity a h x)) x := by
  have h1 := (hasDerivAt_normalCDF (x - (h + a))).comp x ((hasDerivAt_id' x).sub_const (h + a))
  have h2 := (hasDerivAt_normalCDF (x - (h - a))).comp x ((hasDerivAt_id' x).sub_const (h - a))
  have h3 := (hasDerivAt_normalCDF x).sub ((h1.add h2).const_mul 2⁻¹)
  have e : cdfDifference a h = fun y ↦ normalCDF y - 2⁻¹ *
      ((normalCDF ∘ fun y ↦ y - (h + a)) y + (normalCDF ∘ fun y ↦ y - (h - a)) y) := by
    funext y
    rfl
  rw [e]
  convert h3 using 1
  rw [mul_one_sub, normalPDF_mul_mixtureDensity]
  ring

theorem integral_normalPDF_one_sub (a h s t : ℝ) :
    ∫ x in s..t, normalPDF x * (1 - mixtureDensity a h x) =
      cdfDifference a h t - cdfDifference a h s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_cdfDifference a h x)
    ((continuous_normalPDF.mul (continuous_const.sub
      (continuous_mixtureDensity a h))).intervalIntegrable s t)

theorem tendsto_cdfDifference_atBot (a h : ℝ) :
    Tendsto (cdfDifference a h) atBot (𝓝 0) := by
  have hs : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ normalCDF (x - c)) atBot (𝓝 0) := fun c ↦
    tendsto_normalCDF_atBot.comp ((tendsto_atBot_add_const_right _ (-c) tendsto_id).congr
      fun x ↦ (sub_eq_add_neg x c).symm)
  have := tendsto_normalCDF_atBot.sub (((hs (h + a)).add (hs (h - a))).const_mul 2⁻¹)
  have e : (0 - 2⁻¹ * (0 + 0) : ℝ) = 0 := by norm_num
  rw [e] at this
  exact this

theorem tendsto_cdfDifference_atTop (a h : ℝ) :
    Tendsto (cdfDifference a h) atTop (𝓝 0) := by
  have hs : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ normalCDF (x - c)) atTop (𝓝 1) := fun c ↦
    tendsto_normalCDF_atTop.comp ((tendsto_atTop_add_const_right _ (-c) tendsto_id).congr
      fun x ↦ (sub_eq_add_neg x c).symm)
  have := tendsto_normalCDF_atTop.sub (((hs (h + a)).add (hs (h - a))).const_mul 2⁻¹)
  have e : (1 - 2⁻¹ * (1 + 1) : ℝ) = 0 := by norm_num
  rw [e] at this
  exact this

theorem integrable_normalPDF_one_sub (a h : ℝ) :
    Integrable fun x ↦ normalPDF x * (1 - mixtureDensity a h x) := by
  have h1 := (integrable_normalPDF.comp_sub_right (h + a)).add
    (integrable_normalPDF.comp_sub_right (h - a))
  refine (integrable_normalPDF.sub (h1.const_mul 2⁻¹)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [mul_one_sub, normalPDF_mul_mixtureDensity]

theorem integral_normalPDF_one_sub_eq_zero (a h : ℝ) :
    ∫ x, normalPDF x * (1 - mixtureDensity a h x) = 0 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_cdfDifference a h)
    (integrable_normalPDF_one_sub a h) (tendsto_cdfDifference_atBot a h)
    (tendsto_cdfDifference_atTop a h), sub_zero]

theorem mixtureDistance_eq_integral_max (a h : ℝ) :
    mixtureDistance a h = ∫ x, max (normalPDF x * (1 - mixtureDensity a h x)) 0 := by
  have hgi := integrable_normalPDF_one_sub a h
  have e : ∀ x, normalPDF x • |1 - mixtureDensity a h x| =
      2 * max (normalPDF x * (1 - mixtureDensity a h x)) 0 -
        normalPDF x * (1 - mixtureDensity a h x) := by
    intro x
    have hp := normalPDF_pos x
    rw [smul_eq_mul]
    rcases le_total (1 - mixtureDensity a h x) 0 with hc | hc
    · rw [abs_of_nonpos hc, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le hc)]
      ring
    · rw [abs_of_nonneg hc, max_eq_left (mul_nonneg hp.le hc)]
      ring
  rw [mixtureDistance_eq, integral_gaussianReal_eq]
  simp_rw [e]
  rw [integral_sub (hgi.pos_part.const_mul 2) hgi, integral_const_mul,
    integral_normalPDF_one_sub_eq_zero]
  ring

theorem sub_le_mixtureDistance (a h : ℝ) {s t : ℝ} (hst : s ≤ t) :
    cdfDifference a h t - cdfDifference a h s ≤ mixtureDistance a h := by
  have hgi := integrable_normalPDF_one_sub a h
  rw [← integral_normalPDF_one_sub, mixtureDistance_eq_integral_max,
    intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc]
  refine integral_mono (hgi.indicator measurableSet_Ioc) hgi.pos_part fun x ↦ ?_
  by_cases hx : x ∈ Ioc s t
  · rw [indicator_of_mem hx]
    exact le_max_left _ _
  · rw [indicator_of_notMem hx]
    exact le_max_right _ _

theorem mixtureDistance_eq_sub (a h : ℝ) {s t : ℝ} (hst : s ≤ t)
    (hin : ∀ x ∈ Icc s t, mixtureDensity a h x ≤ 1)
    (hout : ∀ x, x ∉ Ioo s t → 1 ≤ mixtureDensity a h x) :
    mixtureDistance a h = cdfDifference a h t - cdfDifference a h s := by
  rw [← integral_normalPDF_one_sub, mixtureDistance_eq_integral_max,
    intervalIntegral.integral_of_le hst, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hp := normalPDF_pos x
  by_cases hx : x ∈ Ioc s t
  · rw [indicator_of_mem hx]
    exact max_eq_left (mul_nonneg hp.le (by linarith [hin x (Ioc_subset_Icc_self hx)]))
  · rw [indicator_of_notMem hx]
    have hx' : x ∉ Ioo s t := fun h' ↦ hx (Ioo_subset_Ioc_self h')
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [hout x hx']))

theorem convexOn_exp_affine (c d : ℝ) : ConvexOn ℝ univ fun x ↦ exp (c * x - d) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  have := convexOn_exp.2 (mem_univ (c * x - d)) (mem_univ (c * y - d)) hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  convert this using 2
  linear_combination d * hpq

theorem convexOn_mixtureDensity (a h : ℝ) : ConvexOn ℝ univ (mixtureDensity a h) := by
  have := ((convexOn_exp_affine (h + a) ((h + a) ^ 2 / 2)).add
    (convexOn_exp_affine (h - a) ((h - a) ^ 2 / 2))).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  convert this using 1
  funext x
  simp only [mixtureDensity, Pi.add_apply, smul_eq_mul]

theorem le_one_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 ≤ 1) {r x : ℝ}
    (hr : r ≠ 0) (h1 : f r = 1) (hx0 : 0 ≤ x / r) (hx1 : x / r ≤ 1) : f x ≤ 1 := by
  have := hf.2 (mem_univ 0) (mem_univ r) (sub_nonneg.2 hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hr, h1, mul_one] at this
  have h2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hx1)
  linarith

theorem one_le_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 ≤ 1) {r x : ℝ}
    (h1 : f r = 1) (hx : 1 ≤ x / r) : 1 ≤ f x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_div] at hx
    linarith
  have hq : 0 < r / x := by
    rw [← inv_div]
    exact inv_pos.2 (by linarith)
  have hq1 : r / x ≤ 1 := by
    rw [← inv_div]
    exact inv_le_one_of_one_le₀ hx
  have := hf.2 (mem_univ 0) (mem_univ x) (sub_nonneg.2 hq1) hq.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ r hx0, h1] at this
  have h2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hq1)
  by_contra hlt
  push Not at hlt
  have h3 := mul_lt_mul_of_pos_left hlt hq
  linarith

theorem mixtureDensity_zero_lt_one {a : ℝ} (ha : 0 < a) (h : ℝ) : mixtureDensity a h 0 < 1 := by
  unfold mixtureDensity
  simp only [mul_zero, zero_sub]
  have h1 : exp (-((h + a) ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (h + a)])
  have h2 : exp (-((h - a) ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg (h - a)])
  rcases le_total 0 h with hh | hh
  · have : exp (-((h + a) ^ 2 / 2)) < 1 :=
      (exp_lt_exp.2 (by nlinarith : _ < (0 : ℝ))).trans_eq exp_zero
    linarith
  · have : exp (-((h - a) ^ 2 / 2)) < 1 :=
      (exp_lt_exp.2 (by nlinarith : _ < (0 : ℝ))).trans_eq exp_zero
    linarith

theorem one_le_mixtureDensity_of_eq_one {a h c x : ℝ} (hc : c = h + a ∨ c = h - a)
    (hx : c * x - c ^ 2 / 2 = 1) : 1 ≤ mixtureDensity a h x := by
  unfold mixtureDensity
  have h1 := add_one_le_exp (c * x - c ^ 2 / 2)
  rw [hx] at h1
  rcases hc with rfl | rfl
  · have := exp_pos ((h - a) * x - (h - a) ^ 2 / 2)
    rw [hx]
    linarith
  · have := exp_pos ((h + a) * x - (h + a) ^ 2 / 2)
    rw [hx]
    linarith

theorem exists_mixtureDensity_roots {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ mixtureDensity a h r = 1 ∧ mixtureDensity a h s = 1 ∧
      (∀ x ∈ Icc r s, mixtureDensity a h x ≤ 1) ∧
      ∀ x, x ∉ Ioo r s → 1 ≤ mixtureDensity a h x := by
  have hc := (continuous_mixtureDensity a h).continuousOn (s := univ)
  have h0 := mixtureDensity_zero_lt_one ha h
  have hu : 0 < h + a := by linarith [neg_abs_le h]
  have hv : h - a < 0 := by linarith [le_abs_self h]
  set p := (1 + (h + a) ^ 2 / 2) / (h + a) with hp
  set q := (1 + (h - a) ^ 2 / 2) / (h - a) with hq
  have hp0 : 0 < p := div_pos (by positivity) hu
  have hq0 : q < 0 := div_neg_of_pos_of_neg (by positivity) hv
  have hpx : 1 ≤ mixtureDensity a h p := one_le_mixtureDensity_of_eq_one (Or.inl rfl) (by
    rw [hp]
    have := hu.ne'
    field_simp
    ring)
  have hqx : 1 ≤ mixtureDensity a h q := one_le_mixtureDensity_of_eq_one (Or.inr rfl) (by
    rw [hq]
    have := hv.ne
    field_simp
    ring)
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc hp0.le (hc.mono (subset_univ _))
    ⟨h0.le, hpx⟩
  obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc' hq0.le (hc.mono (subset_univ _))
    ⟨h0.le, hqx⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e ↦ by rw [← e] at hs1; linarith
  have hr0 : r < 0 := lt_of_le_of_ne hr.2 fun e ↦ by rw [e] at hr1; linarith
  have hcv := convexOn_mixtureDensity a h
  refine ⟨r, s, hr0, hs0, hr1, hs1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total 0 x with hx0 | hx0
    · exact le_one_of_convexOn hcv h0.le hs0.ne' hs1 (div_nonneg hx0 hs0.le)
        ((div_le_one hs0).2 hx.2)
    · exact le_one_of_convexOn hcv h0.le hr0.ne hr1 (div_nonneg_of_nonpos hx0 hr0.le)
        ((div_le_one_of_neg hr0).2 hx.1)
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · exact one_le_of_convexOn hcv h0.le hr1 ((one_le_div_of_neg hr0).2 hx)
    · exact one_le_of_convexOn hcv h0.le hs1 ((one_le_div hs0).2 hx)

theorem mixtureDistance_eq_roots {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    ∃ r s : ℝ, r < 0 ∧ 0 < s ∧ mixtureDensity a h r = 1 ∧ mixtureDensity a h s = 1 ∧
      mixtureDistance a h = cdfDifference a h s - cdfDifference a h r := by
  obtain ⟨r, s, hr, hs, hr1, hs1, hin, hout⟩ := exists_mixtureDensity_roots ha hh
  exact ⟨r, s, hr, hs, hr1, hs1, mixtureDistance_eq_sub a h (by linarith) hin hout⟩

end B0142
