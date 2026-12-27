module

public import B0142.Detection.Distribution

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem lt_one_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 < 1) {r x : ℝ}
    (hr : r ≠ 0) (h1 : f r = 1) (hx0 : 0 ≤ x / r) (hx1 : x / r < 1) : f x < 1 := by
  have := hf.2 (mem_univ 0) (mem_univ r) (sub_nonneg.2 hx1.le) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hr, h1, mul_one] at this
  have h2 := mul_lt_mul_of_pos_left h0 (sub_pos.2 hx1)
  linarith

theorem one_lt_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (h0 : f 0 < 1) {r x : ℝ}
    (h1 : f r = 1) (hx : 1 < x / r) : 1 < f x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_div] at hx
    linarith
  have hq : 0 < r / x := by
    rw [← inv_div]
    exact inv_pos.2 (by linarith)
  have hq1 : r / x < 1 := by
    rw [← inv_div]
    exact inv_lt_one_of_one_lt₀ hx
  have := hf.2 (mem_univ 0) (mem_univ x) (sub_nonneg.2 hq1.le) hq.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ r hx0, h1] at this
  have h2 := mul_lt_mul_of_pos_left h0 (sub_pos.2 hq1)
  by_contra hle
  push Not at hle
  have h3 := mul_le_mul_of_nonneg_left hle hq.le
  linarith

theorem mixtureDensity_neg (a h x : ℝ) : mixtureDensity a h (-x) = mixtureDensity a (-h) x := by
  unfold mixtureDensity
  ring_nf

theorem exists_positive_root {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    ∃ s, 0 < s ∧ mixtureDensity a h s = 1 := by
  obtain ⟨r, s, -, hs, -, hs1, -⟩ := exists_mixtureDensity_roots ha hh
  exact ⟨s, hs, hs1⟩

noncomputable def positiveRoot (a h : ℝ) : ℝ :=
  if hh : 0 < a ∧ |h| < a then (exists_positive_root hh.1 hh.2).choose else 0

noncomputable def negativeRoot (a h : ℝ) : ℝ := -positiveRoot a (-h)

theorem positiveRoot_spec {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    0 < positiveRoot a h ∧ mixtureDensity a h (positiveRoot a h) = 1 := by
  unfold positiveRoot
  split_ifs with hc
  · exact (exists_positive_root hc.1 hc.2).choose_spec
  · exact absurd ⟨ha, hh⟩ hc

theorem negativeRoot_spec {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    negativeRoot a h < 0 ∧ mixtureDensity a h (negativeRoot a h) = 1 := by
  have := positiveRoot_spec ha (by rwa [abs_neg] : |-h| < a)
  refine ⟨neg_neg_of_pos this.1, ?_⟩
  rw [negativeRoot, mixtureDensity_neg]
  exact this.2

theorem mixtureDensity_le_one_of_le_positiveRoot {a h x : ℝ} (ha : 0 < a) (hh : |h| < a)
    (hx0 : 0 ≤ x) (hx : x ≤ positiveRoot a h) : mixtureDensity a h x ≤ 1 := by
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh
  exact le_one_of_convexOn (convexOn_mixtureDensity a h) (mixtureDensity_zero_lt_one ha h).le
    hs.ne' hs1 (div_nonneg hx0 hs.le) ((div_le_one hs).2 hx)

theorem one_lt_mixtureDensity_of_positiveRoot_lt {a h x : ℝ} (ha : 0 < a) (hh : |h| < a)
    (hx : positiveRoot a h < x) : 1 < mixtureDensity a h x := by
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh
  exact one_lt_of_convexOn (convexOn_mixtureDensity a h) (mixtureDensity_zero_lt_one ha h) hs1
    ((one_lt_div hs).2 hx)

theorem mixtureDensity_lt_one_of_lt_positiveRoot {a h x : ℝ} (ha : 0 < a) (hh : |h| < a)
    (hx0 : 0 ≤ x) (hx : x < positiveRoot a h) : mixtureDensity a h x < 1 := by
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh
  exact lt_one_of_convexOn (convexOn_mixtureDensity a h) (mixtureDensity_zero_lt_one ha h)
    hs.ne' hs1 (div_nonneg hx0 hs.le) ((div_lt_one hs).2 hx)

theorem mixtureDistance_eq_cdfDifference_roots {a h : ℝ} (ha : 0 < a) (hh : |h| < a) :
    mixtureDistance a h =
      cdfDifference a h (positiveRoot a h) - cdfDifference a h (negativeRoot a h) := by
  have hh' : |-h| < a := by rwa [abs_neg]
  obtain ⟨hs, -⟩ := positiveRoot_spec ha hh
  obtain ⟨hr, -⟩ := negativeRoot_spec ha hh
  refine mixtureDistance_eq_sub a h (by linarith) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases le_total 0 x with hx0 | hx0
    · exact mixtureDensity_le_one_of_le_positiveRoot ha hh hx0 hx.2
    · rw [← neg_neg x, mixtureDensity_neg]
      exact mixtureDensity_le_one_of_le_positiveRoot ha hh' (by linarith)
        (by have := hx.1; rw [negativeRoot] at this; linarith)
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · rcases hx.lt_or_eq with hx | hx
      · rw [← neg_neg x, mixtureDensity_neg]
        refine (one_lt_mixtureDensity_of_positiveRoot_lt ha hh' ?_).le
        rw [negativeRoot] at hx
        linarith
      · rw [hx]
        exact (negativeRoot_spec ha hh).2.ge
    · rcases hx.lt_or_eq with hx | hx
      · exact (one_lt_mixtureDensity_of_positiveRoot_lt ha hh hx).le
      · rw [← hx]
        exact (positiveRoot_spec ha hh).2.ge

theorem continuous_mixtureDensity_shift (a x : ℝ) : Continuous fun h ↦ mixtureDensity a h x := by
  unfold mixtureDensity
  fun_prop

theorem continuousOn_positiveRoot {a : ℝ} (ha : 0 < a) :
    ContinuousOn (positiveRoot a) (Ioo (-a) a) := by
  rw [Metric.continuousOn_iff]
  intro h₀ hh₀ ε hε
  have hh₀' : |h₀| < a := abs_lt.2 hh₀
  obtain ⟨hs₀, -⟩ := positiveRoot_spec ha hh₀'
  set s₀ := positiveRoot a h₀
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε (s₀ / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε (by linarith)
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have hes : e ≤ s₀ / 2 := by rw [he]; exact min_le_right _ _
  have hlo : mixtureDensity a h₀ (s₀ - e) < 1 :=
    mixtureDensity_lt_one_of_lt_positiveRoot ha hh₀' (by linarith) (by linarith)
  have hhi : 1 < mixtureDensity a h₀ (s₀ + e) :=
    one_lt_mixtureDensity_of_positiveRoot_lt ha hh₀' (by linarith)
  have ev1 := (continuous_mixtureDensity_shift a (s₀ - e)).continuousAt.eventually
    (gt_mem_nhds hlo)
  have ev2 := (continuous_mixtureDensity_shift a (s₀ + e)).continuousAt.eventually
    (lt_mem_nhds hhi)
  rw [Metric.eventually_nhds_iff] at ev1 ev2
  obtain ⟨δ₁, hδ₁, h1⟩ := ev1
  obtain ⟨δ₂, hδ₂, h2⟩ := ev2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh hd ↦ ?_⟩
  have hh' : |h| < a := abs_lt.2 hh
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh'
  have k1 : mixtureDensity a h (s₀ - e) < 1 := h1 (hd.trans_le (min_le_left _ _))
  have k2 : 1 < mixtureDensity a h (s₀ + e) := h2 (hd.trans_le (min_le_right _ _))
  have a1 : s₀ - e < positiveRoot a h := by
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · linarith [one_lt_mixtureDensity_of_positiveRoot_lt ha hh' hc]
    · rw [hc] at hs1
      linarith
  have a2 : positiveRoot a h < s₀ + e := by
    by_contra hc
    push Not at hc
    linarith [mixtureDensity_le_one_of_le_positiveRoot ha hh' (by linarith) hc]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuousOn_negativeRoot {a : ℝ} (ha : 0 < a) :
    ContinuousOn (negativeRoot a) (Ioo (-a) a) := by
  have := (continuousOn_positiveRoot ha).comp continuous_neg.continuousOn
    (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩ : MapsTo (fun x : ℝ ↦ -x)
      (Ioo (-a) a) (Ioo (-a) a))
  exact this.neg

end B0142
