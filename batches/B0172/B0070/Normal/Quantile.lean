module

public import B0070.Normal.Basic

@[expose] public section

namespace B0070

open MeasureTheory Real Set Filter Topology

theorem exists_normalCdf_eq {q : ℝ} (hq : q ∈ Ioo 0 1) : ∃ z, normalCdf z = q := by
  obtain ⟨a, ha⟩ := (tendsto_normalCdf_atBot.eventually (gt_mem_nhds hq.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_normalCdf_atTop.eventually (lt_mem_nhds hq.2)).exists
  have hab : a ≤ b := by
    by_contra h
    exact absurd (strictMono_normalCdf.monotone (le_of_lt (not_le.1 h))) (not_le.2 (ha.trans hb))
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc hab continuous_normalCdf.continuousOn
    ⟨ha.le, hb.le⟩
  exact ⟨z, hz⟩

open Classical in
noncomputable def normalQuantile (q : ℝ) : ℝ :=
  if hq : q ∈ Ioo 0 1 then Classical.choose (exists_normalCdf_eq hq) else 0

theorem normalCdf_normalQuantile {q : ℝ} (hq : q ∈ Ioo 0 1) :
    normalCdf (normalQuantile q) = q := by
  rw [normalQuantile, dite_eq_left hq]
  exact Classical.choose_spec (exists_normalCdf_eq hq)

theorem normalCdf_mem_Ioo (z : ℝ) : normalCdf z ∈ Ioo 0 1 :=
  ⟨normalCdf_pos z, normalCdf_lt_one z⟩

theorem normalQuantile_normalCdf (z : ℝ) : normalQuantile (normalCdf z) = z :=
  strictMono_normalCdf.injective (normalCdf_normalQuantile (normalCdf_mem_Ioo z))

theorem normalQuantile_eq_iff {q z : ℝ} (hq : q ∈ Ioo 0 1) :
    normalQuantile q = z ↔ normalCdf z = q := by
  constructor
  · rintro rfl
    exact normalCdf_normalQuantile hq
  · rintro rfl
    exact normalQuantile_normalCdf z

theorem strictMonoOn_normalQuantile : StrictMonoOn normalQuantile (Ioo 0 1) := by
  intro p hp q hq hpq
  rw [← strictMono_normalCdf.lt_iff_lt, normalCdf_normalQuantile hp, normalCdf_normalQuantile hq]
  exact hpq

theorem normalQuantile_one_sub {q : ℝ} (hq : q ∈ Ioo 0 1) :
    normalQuantile (1 - q) = -normalQuantile q := by
  rw [normalQuantile_eq_iff ⟨by linarith [hq.2], by linarith [hq.1]⟩, normalCdf_neg,
    normalCdf_normalQuantile hq]

theorem continuousAt_normalQuantile {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ContinuousAt normalQuantile q := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds strictMonoOn_normalQuantile.monotoneOn
    (isOpen_Ioo.mem_nhds hq) ?_
  have : normalQuantile '' Ioo 0 1 = univ := by
    refine eq_univ_of_forall fun z ↦ ⟨normalCdf z, normalCdf_mem_Ioo z, ?_⟩
    exact normalQuantile_normalCdf z
  rw [this]
  exact univ_mem

theorem continuousOn_normalQuantile : ContinuousOn normalQuantile (Ioo 0 1) :=
  fun _ hq ↦ (continuousAt_normalQuantile hq).continuousWithinAt

theorem measurable_normalQuantile : Measurable normalQuantile := by
  classical
  have h : normalQuantile = (Ioo 0 1).piecewise normalQuantile (fun _ ↦ 0) := by
    ext q
    by_cases hq : q ∈ Ioo (0 : ℝ) 1
    · simp [hq]
    · simp only [piecewise, hq, ite_false]
      rw [normalQuantile, dite_eq_right hq]
  rw [h]
  exact continuousOn_normalQuantile.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem hasDerivAt_normalQuantile {q : ℝ} (hq : q ∈ Ioo 0 1) :
    HasDerivAt normalQuantile (phi (normalQuantile q))⁻¹ q :=
  HasDerivAt.of_local_left_inverse (continuousAt_normalQuantile hq)
    (hasDerivAt_normalCdf _) (phi_pos _).ne'
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hq) fun _ hp ↦ normalCdf_normalQuantile hp)

theorem phi_normalQuantile_one_sub {q : ℝ} (hq : q ∈ Ioo 0 1) :
    phi (normalQuantile (1 - q)) = phi (normalQuantile q) := by
  rw [normalQuantile_one_sub hq, phi_neg]

end B0070
