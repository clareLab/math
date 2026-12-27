module

public import B0142.Detection.Roots

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem one_le_mixtureDensity_of_positiveRoot_le {b h x : ℝ} (hb : 0 < b) (hh : |h| < b)
    (hx : positiveRoot b h ≤ x) : 1 ≤ mixtureDensity b h x := by
  rcases hx.lt_or_eq with hx | hx
  · exact (one_lt_mixtureDensity_of_positiveRoot_lt hb hh hx).le
  · rw [← hx]
    exact (positiveRoot_spec hb hh).2.ge

theorem cdfDifference_nonneg_of_positiveRoot_le {b h σ : ℝ} (hb : 0 < b) (hh : |h| < b)
    (hσ : positiveRoot b h ≤ σ) : 0 ≤ cdfDifference b h σ := by
  refine le_of_tendsto (tendsto_cdfDifference_atTop b h)
    ((eventually_ge_atTop σ).mono fun t ht ↦ ?_)
  have h1 : 0 ≤ ∫ x in σ..t, -(normalPDF x * (1 - mixtureDensity b h x)) :=
    intervalIntegral.integral_nonneg ht fun x hx ↦ by
      have := one_le_mixtureDensity_of_positiveRoot_le hb hh (hσ.trans hx.1)
      nlinarith [normalPDF_pos x]
  rw [intervalIntegral.integral_neg, integral_normalPDF_one_sub] at h1
  linarith

theorem cdfDifference_negativeRoot_le {b h : ℝ} (hb : 0 < b) (hh : |h| < b) (σ : ℝ) :
    cdfDifference b h (negativeRoot b h) ≤ cdfDifference b h σ := by
  have hT := mixtureDistance_eq_cdfDifference_roots hb hh
  have hlow : ∀ σ ≤ positiveRoot b h,
      cdfDifference b h (negativeRoot b h) ≤ cdfDifference b h σ := fun σ hσ ↦ by
    have := sub_le_mixtureDistance b h hσ
    linarith
  rcases le_total σ (positiveRoot b h) with hσ | hσ
  · exact hlow σ hσ
  · have h0 : cdfDifference b h (negativeRoot b h) ≤ 0 :=
      ge_of_tendsto (tendsto_cdfDifference_atBot b h)
        ((eventually_le_atBot (positiveRoot b h)).mono fun s hs ↦ hlow s hs)
    linarith [cdfDifference_nonneg_of_positiveRoot_le hb hh hσ]

theorem cdfDifference_negativeRoot_nonpos {b h : ℝ} (hb : 0 < b) (hh : |h| < b) :
    cdfDifference b h (negativeRoot b h) ≤ 0 :=
  ge_of_tendsto (tendsto_cdfDifference_atBot b h)
    (Eventually.of_forall fun s ↦ cdfDifference_negativeRoot_le hb hh s)

theorem positiveRoot_le_of_one_le {b h c : ℝ} (hb : 0 < b) (hh : |h| < b) (hc0 : 0 ≤ c)
    (hc : 1 ≤ mixtureDensity b h c) : positiveRoot b h ≤ c := by
  by_contra hlt
  push Not at hlt
  linarith [mixtureDensity_lt_one_of_lt_positiveRoot hb hh hc0 hlt]

theorem half_lt_positiveRoot {b h : ℝ} (hb : 0 < b) (hh : |h| < b) :
    (h + b) / 2 < positiveRoot b h := by
  by_contra hle
  push Not at hle
  have h1 := one_le_mixtureDensity_of_positiveRoot_le hb hh hle
  have hhb : h < b := (le_abs_self h).trans_lt hh
  unfold mixtureDensity at h1
  rw [show (h + b) * ((h + b) / 2) - (h + b) ^ 2 / 2 = 0 by ring, exp_zero,
    show (h - b) * ((h + b) / 2) - (h - b) ^ 2 / 2 = (h - b) * b by ring] at h1
  have : exp ((h - b) * b) < 1 := exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (by linarith) hb)
  linarith

theorem continuous_mixtureDensity_prod (x : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ mixtureDensity q.1 q.2 x := by
  unfold mixtureDensity
  fun_prop

theorem isOpen_roots_domain : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < q.1} :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst)

theorem continuousAt_positiveRoot {b h : ℝ} (hb : 0 < b) (hh : |h| < b) :
    ContinuousAt (fun q : ℝ × ℝ ↦ positiveRoot q.1 q.2) (b, h) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hs₀, -⟩ := positiveRoot_spec hb hh
  set s₀ := positiveRoot b h
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε (s₀ / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε (by linarith)
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have hes : e ≤ s₀ / 2 := by rw [he]; exact min_le_right _ _
  have hlo : mixtureDensity b h (s₀ - e) < 1 :=
    mixtureDensity_lt_one_of_lt_positiveRoot hb hh (by linarith) (by linarith)
  have hhi : 1 < mixtureDensity b h (s₀ + e) :=
    one_lt_mixtureDensity_of_positiveRoot_lt hb hh (by linarith)
  have ev1 := (continuous_mixtureDensity_prod (s₀ - e)).continuousAt (x := (b, h)) |>.eventually
    (gt_mem_nhds hlo)
  have ev2 := (continuous_mixtureDensity_prod (s₀ + e)).continuousAt (x := (b, h)) |>.eventually
    (lt_mem_nhds hhi)
  have ev3 := isOpen_roots_domain.mem_nhds (show (b, h) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < q.1}
    from ⟨hb, hh⟩)
  rw [Metric.mem_nhds_iff] at ev3
  rw [Metric.eventually_nhds_iff] at ev1 ev2
  obtain ⟨δ₁, hδ₁, h1⟩ := ev1
  obtain ⟨δ₂, hδ₂, h2⟩ := ev2
  obtain ⟨δ₃, hδ₃, h3⟩ := ev3
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun q hd ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ : 0 < q.1 ∧ |q.2| < q.1 :=
    h3 (Metric.mem_ball.2 (hd.trans_le (min_le_right _ _)))
  obtain ⟨hs, hs1⟩ := positiveRoot_spec hq1 hq2
  have k1 : mixtureDensity q.1 q.2 (s₀ - e) < 1 :=
    h1 (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have k2 : 1 < mixtureDensity q.1 q.2 (s₀ + e) :=
    h2 (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have a1 : s₀ - e < positiveRoot q.1 q.2 := by
    by_contra hc
    push Not at hc
    linarith [one_le_mixtureDensity_of_positiveRoot_le hq1 hq2 hc]
  have a2 : positiveRoot q.1 q.2 < s₀ + e := by
    by_contra hc
    push Not at hc
    linarith [mixtureDensity_le_one_of_le_positiveRoot hq1 hq2 (by linarith) hc]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuousAt_negativeRoot {b h : ℝ} (hb : 0 < b) (hh : |h| < b) :
    ContinuousAt (fun q : ℝ × ℝ ↦ negativeRoot q.1 q.2) (b, h) := by
  have hh' : |-h| < b := by rwa [abs_neg]
  have h1 := continuousAt_positiveRoot hb hh'
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, -q.2)) (b, h) := by fun_prop
  have h3 := ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1, -q.2)) h1 h2
  exact h3.neg

end B0142
