module

public import B0070.Normal.Quantile
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Defs

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def quantile (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {t | u ≤ cdf μ t}

section

variable {μ : Measure ℝ}

theorem bddBelow_setOf_le_cdf {u : ℝ} (hu : 0 < u) : BddBelow {t | u ≤ cdf μ t} := by
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot (μ := μ))).2 u hu)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  by_contra h
  exact absurd ht (not_le.2 (ht₀ t (not_le.1 h).le))

theorem nonempty_setOf_le_cdf {u : ℝ} (hu : u < 1) : {t | u ≤ cdf μ t}.Nonempty := by
  obtain ⟨t, ht⟩ := ((tendsto_order.1 (tendsto_cdf_atTop (μ := μ))).1 u hu).exists
  exact ⟨t, ht.le⟩

theorem quantile_le_of_le_cdf {u t : ℝ} (hu : 0 < u) (h : u ≤ cdf μ t) : quantile μ u ≤ t :=
  csInf_le (bddBelow_setOf_le_cdf hu) h

theorem le_cdf_quantile {u : ℝ} (hu : u ∈ Ioo 0 1) : u ≤ cdf μ (quantile μ u) := by
  by_contra h
  have hev : ∀ᶠ t in 𝓝[≥] (quantile μ u), cdf μ t < u :=
    (tendsto_order.1 ((cdf μ).right_continuous (quantile μ u))).2 u (not_le.1 h)
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (nonempty_setOf_le_cdf hu.2) ht
  have hqs : quantile μ u ≤ s := csInf_le (bddBelow_setOf_le_cdf hu.1) hs
  exact absurd (show cdf μ s < u from hsub ⟨hqs, hst⟩) (not_lt.2 (show u ≤ cdf μ s from hs))

theorem quantile_le_iff {u t : ℝ} (hu : u ∈ Ioo 0 1) : quantile μ u ≤ t ↔ u ≤ cdf μ t :=
  ⟨fun h ↦ (le_cdf_quantile hu).trans ((cdf μ).mono h), quantile_le_of_le_cdf hu.1⟩

theorem monotoneOn_quantile : MonotoneOn (quantile μ) (Ioo 0 1) := fun _ hu _ hv huv ↦
  (quantile_le_iff hu).2 (huv.trans (le_cdf_quantile hv))

theorem quantile_normalCdf_le_iff {g t : ℝ} :
    quantile μ (B0070.normalCdf g) ≤ t ↔ B0070.normalCdf g ≤ cdf μ t :=
  quantile_le_iff (B0070.normalCdf_mem_Ioo g)

theorem monotone_quantile_normalCdf : Monotone fun g ↦ quantile μ (B0070.normalCdf g) :=
  fun _ _ h ↦ monotoneOn_quantile (B0070.normalCdf_mem_Ioo _) (B0070.normalCdf_mem_Ioo _)
    (B0070.strictMono_normalCdf.monotone h)

theorem preimage_quantile_normalCdf_Iic (t : ℝ) :
    (fun g ↦ quantile μ (B0070.normalCdf g)) ⁻¹' Iic t = {g | B0070.normalCdf g ≤ cdf μ t} := by
  ext g
  exact quantile_normalCdf_le_iff

theorem measurable_quantile_normalCdf : Measurable fun g ↦ quantile μ (B0070.normalCdf g) := by
  refine measurable_of_Iic fun t ↦ ?_
  rw [preimage_quantile_normalCdf_Iic]
  exact measurableSet_le B0070.continuous_normalCdf.measurable measurable_const

end

theorem gaussianReal_setOf_normalCdf_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    gaussianReal 0 1 {g | B0070.normalCdf g ≤ c} = ENNReal.ofReal c := by
  rcases hc0.lt_or_eq with hc0 | rfl
  · rcases hc1.lt_or_eq with hc1 | rfl
    · have hset : {g | B0070.normalCdf g ≤ c} = Iic (B0070.normalQuantile c) := by
        ext g
        simp only [mem_ofPred_eq, mem_Iic]
        conv_lhs => rw [← B0070.normalCdf_normalQuantile ⟨hc0, hc1⟩]
        exact B0070.strictMono_normalCdf.le_iff_le
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        B0070.gaussianReal_real_Iic, B0070.normalCdf_normalQuantile ⟨hc0, hc1⟩]
    · have hset : {g | B0070.normalCdf g ≤ 1} = univ :=
        eq_univ_of_forall fun g ↦ B0070.normalCdf_le_one g
      rw [hset, measure_univ, ENNReal.ofReal_one]
  · have hset : {g | B0070.normalCdf g ≤ 0} = ∅ :=
      eq_empty_of_forall_notMem fun g hg ↦ absurd hg (not_le.2 (B0070.normalCdf_pos g))
    rw [hset, measure_empty, ENNReal.ofReal_zero]

theorem map_quantile_normalCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (gaussianReal 0 1).map (fun g ↦ quantile μ (B0070.normalCdf g)) = μ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply measurable_quantile_normalCdf measurableSet_Iic, ← ofReal_cdf,
    preimage_quantile_normalCdf_Iic]
  exact gaussianReal_setOf_normalCdf_le (cdf_nonneg μ t) (cdf_le_one μ t)

theorem measurable_quantile_normalCdf_kernel {Y : Type*} [MeasurableSpace Y] (κ : Kernel Y ℝ)
    [IsMarkovKernel κ] : Measurable fun p : Y × ℝ ↦ quantile (κ p.1) (B0070.normalCdf p.2) := by
  refine measurable_of_Iic fun t ↦ ?_
  have hpre : (fun p : Y × ℝ ↦ quantile (κ p.1) (B0070.normalCdf p.2)) ⁻¹' Iic t =
      {p | B0070.normalCdf p.2 ≤ ((κ p.1) (Iic t)).toReal} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    rw [quantile_normalCdf_le_iff, cdf_eq_real, measureReal_def]
  rw [hpre]
  exact measurableSet_le (B0070.continuous_normalCdf.measurable.comp measurable_snd)
    ((κ.measurable_coe measurableSet_Iic).comp measurable_fst).ennreal_toReal

end B0124
