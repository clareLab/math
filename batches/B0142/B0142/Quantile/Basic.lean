module

public import B0142.OneDim.NormalInverse
public import Mathlib.Probability.CDF

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def quantile (ν : Measure ℝ) (p : ℝ) : ℝ := sInf {s | p ≤ cdf ν s}

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem quantile_set_nonempty {p : ℝ} (hp : p < 1) : {s | p ≤ cdf ν s}.Nonempty := by
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hp)).exists
  exact ⟨b, hb.le⟩

omit [IsProbabilityMeasure ν] in
theorem quantile_set_bddBelow {p : ℝ} (hp : 0 < p) : BddBelow {s | p ≤ cdf ν s} := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hp)).exists
  refine ⟨a, fun s hs ↦ ?_⟩
  by_contra h
  push Not at h
  have h1 := monotone_cdf ν h.le
  have h2 : p ≤ cdf ν s := hs
  linarith

omit [IsProbabilityMeasure ν] in
theorem le_cdf_quantile {p : ℝ} (hp : p ∈ Ioo 0 1) : p ≤ cdf ν (quantile ν p) := by
  have hne := quantile_set_nonempty (ν := ν) hp.2
  have hr := ((cdf ν).right_continuous (quantile ν p)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ge_of_tendsto hr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
  exact le_trans hs (monotone_cdf ν hst.le)

omit [IsProbabilityMeasure ν] in
theorem quantile_le_iff {p : ℝ} (hp : p ∈ Ioo 0 1) (s : ℝ) :
    quantile ν p ≤ s ↔ p ≤ cdf ν s :=
  ⟨fun h ↦ (le_cdf_quantile hp).trans (monotone_cdf ν h),
    fun h ↦ csInf_le (quantile_set_bddBelow hp.1) h⟩

omit [IsProbabilityMeasure ν] in
theorem monotoneOn_quantile : MonotoneOn (quantile ν) (Ioo 0 1) :=
  fun _ hp _ hq hpq ↦ (quantile_le_iff hp _).2 (hpq.trans (le_cdf_quantile hq))

omit [IsProbabilityMeasure ν] in
theorem monotone_quantile_normalCDF : Monotone (fun z ↦ quantile ν (normalCDF z)) :=
  fun a b h ↦ monotoneOn_quantile (normalCDF_mem_Ioo a) (normalCDF_mem_Ioo b)
    (strictMono_normalCDF.monotone h)

theorem map_quantile_normalCDF :
    (gaussianReal 0 1).map (fun z ↦ quantile ν (normalCDF z)) = ν := by
  have hm : Measurable (fun z ↦ quantile ν (normalCDF z)) :=
    monotone_quantile_normalCDF.measurable
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf ν s]
  have hset : (fun z ↦ quantile ν (normalCDF z)) ⁻¹' Iic s = {z | normalCDF z ≤ cdf ν s} := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    exact quantile_le_iff (normalCDF_mem_Ioo z) s
  rw [hset]
  rcases (cdf_nonneg ν s).eq_or_lt with h0 | h0
  · have : {z | normalCDF z ≤ cdf ν s} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, ← h0]
      exact normalCDF_pos z
    rw [this, ← h0]
    simp
  rcases (cdf_le_one ν s).eq_or_lt with h1 | h1
  · have : {z | normalCDF z ≤ cdf ν s} = univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, iff_true, h1]
      exact (normalCDF_lt_one z).le
    rw [this, h1]
    simp
  · have : {z | normalCDF z ≤ cdf ν s} = Iic (normalQuantile (cdf ν s)) := by
      ext z
      simp only [mem_ofPred_eq, mem_Iic]
      constructor
      · intro h
        rw [← normalQuantile_normalCDF z]
        exact monotoneOn_normalQuantile (normalCDF_mem_Ioo z) ⟨h0, h1⟩ h
      · intro h
        have := strictMono_normalCDF.monotone h
        rwa [normalCDF_normalQuantile ⟨h0, h1⟩] at this
    rw [this, gaussianReal_Iic, normalCDF_normalQuantile ⟨h0, h1⟩]

end B0142
