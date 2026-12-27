module

public import B0142.Detection.Boundary
public import B0142.Detection.Envelope
public import B0142.Detection.Monotone
public import B0142.Detection.Transition
public import B0142.OneDim.Monotone

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem neg_of_no_zero {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hy : f y < 0) (hz : ∀ t ∈ Icc x y, f t ≠ 0) : f x < 0 := by
  by_contra hx
  push Not at hx
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hxy hf ⟨hy.le, hx⟩
  exact hz t ht ht0

theorem pos_of_no_zero {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hx : 0 < f x) (hz : ∀ t ∈ Icc x y, f t ≠ 0) : 0 < f y := by
  by_contra hy
  push Not at hy
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hxy hf ⟨hy, hx.le⟩
  exact hz t ht ht0

theorem continuousOn_root_sum {a : ℝ} (ha : 0 < a) {x y : ℝ} (hx : 0 < x) (hy : y < a) :
    ContinuousOn (fun h ↦ positiveRoot a h + negativeRoot a h) (Icc x y) :=
  ((continuousOn_positiveRoot ha).add (continuousOn_negativeRoot ha)).mono fun t ht ↦
    ⟨by linarith [ht.1], ht.2.trans_lt hy⟩

theorem minimalMixtureDistance_eq_of_lt {a m : ℝ} (ha : 0 < a) (hm : m ∈ Icc 0 a)
    (hmin : ∀ h ∈ Icc 0 a, h ≠ m → mixtureDistance a m < mixtureDistance a h) :
    ∀ h ∈ Icc 0 a, (mixtureDistance a h = minimalMixtureDistance a ↔ h = m) := by
  obtain ⟨h', hh', he⟩ := exists_mixtureDistance_eq_min ha
  have hm' : h' = m := by
    by_contra hne
    have h1 := hmin h' hh' hne
    have h2 := minimalMixtureDistance_le hm
    linarith
  subst hm'
  intro h hh
  constructor
  · intro e
    by_contra hne
    have := hmin h hh hne
    linarith
  · rintro rfl
    exact he

theorem right_lt_of_root_sum_neg {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a)
    (hσ : positiveRoot a h + negativeRoot a h < 0) :
    ∃ δ > 0, ∀ k ∈ Ioo h (h + δ), mixtureDistance a h < mixtureDistance a k := by
  have hh' : |h| < a := by
    rw [abs_of_pos hh.1]
    exact hh.2
  exact exists_right_lt_mixtureDistance (negativeRoot_spec ha hh').1
    (positiveRoot_spec ha hh').1 (negativeRoot_spec ha hh').2 (positiveRoot_spec ha hh').2
    (mixtureDistance_eq_cdfDifference_roots ha hh') hσ

theorem left_lt_of_root_sum_pos {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a)
    (hσ : 0 < positiveRoot a h + negativeRoot a h) :
    ∃ δ > 0, ∀ k ∈ Ioo (h - δ) h, mixtureDistance a h < mixtureDistance a k := by
  have hh' : |h| < a := by
    rw [abs_of_pos hh.1]
    exact hh.2
  exact exists_left_lt_mixtureDistance (negativeRoot_spec ha hh').1
    (positiveRoot_spec ha hh').1 (negativeRoot_spec ha hh').2 (positiveRoot_spec ha hh').2
    (mixtureDistance_eq_cdfDifference_roots ha hh') hσ

theorem unique_minimiser_zero {a : ℝ} (ha : 0 < a)
    (hσ : ∀ h ∈ Ioo 0 a, positiveRoot a h + negativeRoot a h < 0) :
    ∀ h ∈ Icc 0 a, (mixtureDistance a h = minimalMixtureDistance a ↔ h = 0) := by
  have hmono : StrictMonoOn (mixtureDistance a) (Icc 0 a) :=
    strictMonoOn_of_forall_right_lt (continuous_mixtureDistance a).continuousOn fun h hh ↦
      right_lt_of_root_sum_neg ha hh (hσ h hh)
  refine minimalMixtureDistance_eq_of_lt ha ⟨le_rfl, ha.le⟩ fun h hh hne ↦ ?_
  exact hmono ⟨le_rfl, ha.le⟩ hh (lt_of_le_of_ne hh.1 (Ne.symm hne))

theorem unique_minimiser_interior {a h₁ : ℝ} (ha : 0 < a) (hh₁ : h₁ ∈ Ioo 0 a)
    (hpos : ∀ h ∈ Ioo 0 h₁, 0 < positiveRoot a h + negativeRoot a h)
    (hneg : ∀ h ∈ Ioo h₁ a, positiveRoot a h + negativeRoot a h < 0) :
    ∃ h ∈ Ioo 0 a, mixtureDistance a h = minimalMixtureDistance a ∧
      ∀ h' ∈ Icc 0 a, mixtureDistance a h' = minimalMixtureDistance a → h' = h := by
  have hanti : StrictAntiOn (mixtureDistance a) (Icc 0 h₁) :=
    strictAntiOn_of_forall_left_lt (continuous_mixtureDistance a).continuousOn fun h hh ↦
      left_lt_of_root_sum_pos ha ⟨hh.1, hh.2.trans hh₁.2⟩ (hpos h hh)
  have hmono : StrictMonoOn (mixtureDistance a) (Icc h₁ a) :=
    strictMonoOn_of_forall_right_lt (continuous_mixtureDistance a).continuousOn fun h hh ↦
      right_lt_of_root_sum_neg ha ⟨hh₁.1.trans hh.1, hh.2⟩ (hneg h hh)
  have key := minimalMixtureDistance_eq_of_lt ha ⟨hh₁.1.le, hh₁.2.le⟩ fun h hh hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hh.1, hlt.le⟩ ⟨hh₁.1.le, le_rfl⟩ hlt
    · exact hmono ⟨le_rfl, hh₁.2.le⟩ ⟨hgt.le, hh.2⟩ hgt
  exact ⟨h₁, hh₁, (key h₁ ⟨hh₁.1.le, hh₁.2.le⟩).2 rfl, fun h' hh' e ↦ (key h' hh').1 e⟩

theorem root_sum_neg_of_no_zero {a : ℝ} (ha : 0 < a)
    (hz : ∀ h ∈ Ioo 0 a, positiveRoot a h + negativeRoot a h ≠ 0) :
    ∀ h ∈ Ioo 0 a, positiveRoot a h + negativeRoot a h < 0 := by
  obtain ⟨h₂, hh₂, hneg⟩ := exists_root_sum_neg ha
  intro h hh
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = max h₂ h + (a - max h₂ h) / 2 := ⟨_, rfl⟩
  have hm : max h₂ h < a := max_lt hh₂.2 hh.2
  have hy1 : max h₂ h < y := by rw [hy]; linarith
  have hy2 : y < a := by rw [hy]; linarith
  exact neg_of_no_zero (f := fun h ↦ positiveRoot a h + negativeRoot a h)
    ((le_max_right h₂ h).trans hy1.le) (continuousOn_root_sum ha hh.1 hy2)
    (hneg y ⟨(le_max_left _ _).trans_lt hy1, hy2⟩)
    fun t ht ↦ hz t ⟨hh.1.trans_le ht.1, ht.2.trans_lt hy2⟩

theorem root_sum_sign_change {a z : ℝ} (hz : 0 < z) (hroot : 2 * log (cosh z) = z / tanh z)
    (ha : √(2 * log (cosh z)) < a)
    (hone : ∀ h ∈ Ioo 0 a, ∀ h' ∈ Ioo 0 a, positiveRoot a h + negativeRoot a h = 0 →
      positiveRoot a h' + negativeRoot a h' = 0 → h = h') :
    ∃ h₁ ∈ Ioo 0 a, (∀ h ∈ Ioo 0 h₁, 0 < positiveRoot a h + negativeRoot a h) ∧
      ∀ h ∈ Ioo h₁ a, positiveRoot a h + negativeRoot a h < 0 := by
  have ha0 : 0 < a := (sqrt_nonneg _).trans_lt ha
  obtain ⟨η, hη, hηa, hpos⟩ := exists_root_sum_pos hz hroot ha
  obtain ⟨h₂, hh₂, hneg⟩ := exists_root_sum_neg ha0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = max h₂ (η / 2) + (a - max h₂ (η / 2)) / 2 := ⟨_, rfl⟩
  have hm : max h₂ (η / 2) < a := max_lt hh₂.2 (by linarith)
  have hq1 : max h₂ (η / 2) < q := by rw [hq]; linarith
  have hq2 : q < a := by rw [hq]; linarith
  have hpq : η / 2 ≤ q := (le_max_right _ _).trans hq1.le
  have hσp := hpos (η / 2) ⟨by linarith, by linarith⟩
  have hσq := hneg q ⟨(le_max_left _ _).trans_lt hq1, hq2⟩
  obtain ⟨h₁, hh₁, hz₁⟩ := intermediate_value_Icc' hpq
    (continuousOn_root_sum ha0 (by linarith) hq2) ⟨hσq.le, hσp.le⟩
  have hh₁a : h₁ ∈ Ioo 0 a := ⟨by linarith [hh₁.1], hh₁.2.trans_lt hq2⟩
  refine ⟨h₁, hh₁a, fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · have hha : h ∈ Ioo 0 a := ⟨hh.1, hh.2.trans hh₁a.2⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min η h₁ / 2 := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min hη hh₁a.1)
    have htη : t < η := by rw [ht]; linarith [min_le_left η h₁]
    have hth : t < h₁ := by rw [ht]; linarith [min_le_right η h₁, hh₁a.1]
    rcases lt_or_ge h t with hlt | hge
    · exact hpos h ⟨hh.1, hlt.trans htη⟩
    · refine pos_of_no_zero (f := fun h ↦ positiveRoot a h + negativeRoot a h) hge
        (continuousOn_root_sum ha0 ht0 (hh.2.trans hh₁a.2))
        (hpos t ⟨ht0, htη⟩) fun u hu hu0 ↦ ?_
      have := hone u ⟨ht0.trans_le hu.1, hu.2.trans_lt (hh.2.trans hh₁a.2)⟩ h₁ hh₁a hu0 hz₁
      linarith [hu.2, hh.2]
  · have hha : h ∈ Ioo 0 a := ⟨hh₁a.1.trans hh.1, hh.2⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max h₂ h + (a - max h₂ h) / 2 := ⟨_, rfl⟩
    have hm' : max h₂ h < a := max_lt hh₂.2 hh.2
    have ht1 : max h₂ h < t := by rw [ht]; linarith
    have ht2 : t < a := by rw [ht]; linarith
    refine neg_of_no_zero (f := fun h ↦ positiveRoot a h + negativeRoot a h)
      ((le_max_right h₂ h).trans ht1.le)
      (continuousOn_root_sum ha0 hha.1 ht2) (hneg t ⟨(le_max_left _ _).trans_lt ht1, ht2⟩)
      fun u hu hu0 ↦ ?_
    have := hone u ⟨hha.1.trans_le hu.1, hu.2.trans_lt ht2⟩ h₁ hh₁a hu0 hz₁
    linarith [hu.1, hh.1]

theorem detection_minimiser_of_root_sum {z : ℝ} (hz : 0 < z)
    (hroot : 2 * log (cosh z) = z / tanh z)
    (hnone : ∀ a : ℝ, 0 < a → a ≤ √(2 * log (cosh z)) → ∀ h ∈ Ioo 0 a,
      positiveRoot a h + negativeRoot a h ≠ 0)
    (hone : ∀ a : ℝ, √(2 * log (cosh z)) < a → ∀ h ∈ Ioo 0 a, ∀ h' ∈ Ioo 0 a,
      positiveRoot a h + negativeRoot a h = 0 → positiveRoot a h' + negativeRoot a h' = 0 →
        h = h') :
    (∀ a : ℝ, 0 < a → a ≤ √(2 * log (cosh z)) → ∀ h ∈ Icc 0 a,
      (mixtureDistance a h = minimalMixtureDistance a ↔ h = 0)) ∧
    ∀ a : ℝ, √(2 * log (cosh z)) < a → ∃ h ∈ Ioo 0 a,
      mixtureDistance a h = minimalMixtureDistance a ∧
        ∀ h' ∈ Icc 0 a, mixtureDistance a h' = minimalMixtureDistance a → h' = h := by
  refine ⟨fun a ha haz ↦ unique_minimiser_zero ha
    (root_sum_neg_of_no_zero ha (hnone a ha haz)), fun a ha ↦ ?_⟩
  have ha0 : 0 < a := (sqrt_nonneg _).trans_lt ha
  obtain ⟨h₁, hh₁, hpos, hneg⟩ := root_sum_sign_change hz hroot ha (hone a ha)
  exact unique_minimiser_interior ha0 hh₁ hpos hneg

end B0142
