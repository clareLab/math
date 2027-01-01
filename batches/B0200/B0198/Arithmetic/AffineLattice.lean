module

public import B0198.Arithmetic.BoundaryLayer

public section

namespace B0198.Arithmetic

open Bornology MeasureTheory Metric Module Set Filter
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem latticePoints_error {s : Set E} (hs : IsBounded s) (hm : MeasurableSet s)
    (a : E) {R r : ℝ} (hr : 0 < r) (hR : latticeCell L ⊆ closedBall 0 R) :
    |(Nat.card (latticePoints L a (r • s)) : ℝ) / r ^ finrank ℝ E * ZLattice.covolume L μ -
      μ.real s| ≤ μ.real (cthickening (r⁻¹ * R) (frontier s)) := by
  obtain ⟨hu, hf, he⟩ := cellUnion_volume L μ a (hs.smul₀ r)
  have hc : IsBounded (frontier s) := hs.closure.subset frontier_subset_closure
  have ht : μ (r⁻¹ • cellUnion L a (r • s)) ≠ ⊤ := by
    rw [μ.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hv := (abs_measureReal_sub_le_measureReal_symmDiff'
    (hu.const_smul_of_ne_zero (inv_ne_zero hr.ne')).nullMeasurableSet
    hm.nullMeasurableSet ht hs.measure_lt_top.ne).trans
      (measureReal_mono (cellUnion_boundary L a s hr hR) hc.cthickening.measure_lt_top.ne)
  rwa [measureReal_def, μ.addHaar_smul_of_nonneg (inv_nonneg.mpr hr.le), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, he, inv_pow, ← mul_assoc,
    ← div_eq_inv_mul] at hv

theorem latticePoints_limit {s : Set E} (hs : IsBounded s) (hm : MeasurableSet s)
    (hf : μ (frontier s) = 0) (a : ℝ → E) :
    Tendsto (fun r : ℝ => (Nat.card (latticePoints L (a r) (r • s)) : ℝ) / r ^ finrank ℝ E)
      atTop (𝓝 (μ.real s / ZLattice.covolume L μ)) := by
  obtain ⟨R, hR⟩ := (latticeCell_bounded L).subset_closedBall 0
  have hc := hs.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h := (tendsto_measure_cthickening_of_isCompact (μ := μ) hc).comp
    (show Tendsto (fun r : ℝ => r⁻¹ * R) atTop (𝓝 0) by
      simpa using (tendsto_inv_atTop_zero.mul_const R))
  rw [hf] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  let f := fun r : ℝ => (Nat.card (latticePoints L (a r) (r • s)) : ℝ) / r ^ finrank ℝ E
  have hl : Tendsto (fun r => f r * ZLattice.covolume L μ) atTop (𝓝 (μ.real s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Real.norm_eq_abs]
    exact latticePoints_error μ L hs hm (a r) hr hR
  simpa only [mul_div_cancel_right₀ _ (ZLattice.covolume_ne_zero L μ)] using
    hl.div_const (ZLattice.covolume L μ)

end B0198.Arithmetic
