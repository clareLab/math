module

public import B0197.Limits.JointFunctional
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set ZeroAtInfty
open scoped NNReal ENNReal CompactlySupported

noncomputable section

variable {l : ℕ} [Fact (0 < l)] {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fstLift (φ : C_c(Heis l, ℝ≥0)) : C_c(Heis l × K, ℝ≥0) where
  toFun z := φ z.1
  continuous_toFun := φ.continuous.comp continuous_fst
  hasCompactSupport' := HasCompactSupport.intro (φ.hasCompactSupport.isCompact.prod isCompact_univ)
    fun _ hz => image_eq_zero_of_notMem_tsupport fun h => hz (mk_mem_prod h (mem_univ _))

theorem integral_fst_variationMeasure_le (Ξ : StrongDual ℝ C₀(Heis l × K, E)) {C : ℝ}
    (hΞ : ∀ (G : C₀(Heis l × K, E)) (φ : Heis l → ℝ), Integrable φ →
      (∀ g y, ‖G (g, y)‖ ≤ φ g) → Ξ G ≤ C * ∫ g, φ g)
    (φ : C_c(Heis l, ℝ≥0)) :
    ∫ z, (φ z.1 : ℝ) ∂(variationMeasure Ξ) ≤ C * ∫ g, (φ g : ℝ) := by
  have h := integral_variationMeasure Ξ (fstLift φ)
  change ∫ z, (φ z.1 : ℝ) ∂(variationMeasure Ξ) = _ at h
  rw [h]
  exact variationValue_le Ξ fun G hG => hΞ G (fun g => (φ g : ℝ))
    ((NNReal.continuous_coe.comp φ.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left NNReal.coe_zero)) fun g y => hG (g, y)

def thickenedBump {F : Set (Heis l)} (hF : IsCompact F) {δ : ℝ} (hδ : 0 < δ) :
    C_c(Heis l, ℝ≥0) where
  toFun := thickenedIndicator hδ F
  continuous_toFun := (thickenedIndicator hδ F).continuous
  hasCompactSupport' := HasCompactSupport.intro (hF.cthickening (r := δ)) fun x hx => by
    refine thickenedIndicator_zero hδ F fun h => hx ?_
    exact Metric.thickening_subset_cthickening δ F h

theorem variationMeasure_prod_univ_eq_zero (Ξ : StrongDual ℝ C₀(Heis l × K, E)) {C : ℝ}
    (hC : 0 ≤ C)
    (hΞ : ∀ (G : C₀(Heis l × K, E)) (φ : Heis l → ℝ), Integrable φ →
      (∀ g y, ‖G (g, y)‖ ≤ φ g) → Ξ G ≤ C * ∫ g, φ g)
    {F : Set (Heis l)} (hF : IsCompact F) (hF0 : volume F = 0) :
    variationMeasure Ξ (F ×ˢ univ) = 0 := by
  have : IsFiniteMeasure (variationMeasure Ξ) :=
    ⟨(variationMeasure_univ_le Ξ).trans_lt ENNReal.ofReal_lt_top⟩
  have hFm : MeasurableSet (F ×ˢ (univ : Set K)) :=
    hF.isClosed.measurableSet.prod MeasurableSet.univ
  have key : ∀ δ : ℝ, 0 < δ → (variationMeasure Ξ).real (F ×ˢ univ) ≤
      C * volume.real (Metric.cthickening δ F) := by
    intro δ hδ
    set φ := thickenedBump hF hδ with hφ
    have hb : ∀ g, (φ g : ℝ) ≤ 1 := fun g => by
      exact_mod_cast thickenedIndicator_le_one hδ F g
    have h1 : (variationMeasure Ξ).real (F ×ˢ univ) ≤ ∫ z, (φ z.1 : ℝ) ∂(variationMeasure Ξ) := by
      rw [← integral_indicator_one hFm]
      refine integral_mono ((integrable_const 1).indicator hFm)
        (Integrable.of_bound
          (NNReal.continuous_coe.comp (φ.continuous.comp continuous_fst)).aestronglyMeasurable
          1 (Eventually.of_forall fun z => ?_)) fun z => ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact hb z.1
      · by_cases hz : z ∈ F ×ˢ (univ : Set K)
        · rw [indicator_of_mem hz]
          have := thickenedIndicator_one hδ F hz.1
          change (1 : ℝ) ≤ (thickenedIndicator hδ F z.1 : ℝ)
          rw [this, NNReal.coe_one]
        · rw [indicator_of_notMem hz]
          exact NNReal.coe_nonneg _
    have h2 := integral_fst_variationMeasure_le Ξ hΞ φ
    have hcm : MeasurableSet (Metric.cthickening δ F) := Metric.isClosed_cthickening.measurableSet
    have hcf : volume (Metric.cthickening δ F) ≠ ⊤ := (hF.cthickening (r := δ)).measure_lt_top.ne
    have h3 : ∫ g, (φ g : ℝ) ≤ volume.real (Metric.cthickening δ F) := by
      rw [← integral_indicator_one hcm]
      refine integral_mono
        ((NNReal.continuous_coe.comp φ.continuous).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left NNReal.coe_zero))
        ((integrable_indicator_iff hcm).2 (integrableOn_const hcf)) fun g => ?_
      by_cases hg : g ∈ Metric.cthickening δ F
      · rw [indicator_of_mem hg]
        exact hb g
      · rw [indicator_of_notMem hg]
        have : thickenedIndicator hδ F g = 0 :=
          thickenedIndicator_zero hδ F fun h => hg (Metric.thickening_subset_cthickening δ F h)
        change (thickenedIndicator hδ F g : ℝ) ≤ 0
        rw [this, NNReal.coe_zero]
    calc (variationMeasure Ξ).real (F ×ˢ univ) ≤ C * ∫ g, (φ g : ℝ) := h1.trans h2
      _ ≤ C * volume.real (Metric.cthickening δ F) := mul_le_mul_of_nonneg_left h3 hC
  have hlim : Tendsto (fun δ => C * volume.real (Metric.cthickening δ F)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_measure_cthickening_of_isCompact (μ := volume) hF
    rw [hF0] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [measureReal_def] using (tendsto_nhdsWithin_of_tendsto_nhds h').const_mul C
  have hle : (variationMeasure Ξ).real (F ×ˢ univ) ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  have h0 : (variationMeasure Ξ).real (F ×ˢ univ) = 0 := le_antisymm hle measureReal_nonneg
  rwa [measureReal_eq_zero_iff] at h0

theorem map_fst_variationMeasure_absolutelyContinuous (Ξ : StrongDual ℝ C₀(Heis l × K, E))
    {C : ℝ} (hC : 0 ≤ C)
    (hΞ : ∀ (G : C₀(Heis l × K, E)) (φ : Heis l → ℝ), Integrable φ →
      (∀ g y, ‖G (g, y)‖ ≤ φ g) → Ξ G ≤ C * ∫ g, φ g) :
    (variationMeasure Ξ).map Prod.fst ≪ volume := by
  have : IsFiniteMeasure (variationMeasure Ξ) :=
    ⟨(variationMeasure_univ_le Ξ).trans_lt ENNReal.ofReal_lt_top⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  rw [hA.measure_eq_iSup_isCompact]
  refine le_antisymm (iSup₂_le fun F hFA => iSup_le fun hF => ?_) bot_le
  rw [Measure.map_apply measurable_fst hF.isClosed.measurableSet, ← prod_univ]
  exact (variationMeasure_prod_univ_eq_zero Ξ hC hΞ hF
    (measure_mono_null hFA hA0)).le

end

end B0197
