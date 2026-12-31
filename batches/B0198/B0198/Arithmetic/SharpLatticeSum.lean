module

public import B0198.Arithmetic.LatticeCountBound
public import B0198.Arithmetic.BoundaryLayer

public section

namespace B0198.Arithmetic

open MeasureTheory Metric Set Bornology
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem latticePoints_lower {s t : Set E} (hs : IsBounded s) (hm : MeasurableSet s)
    (ht : IsBounded t) {ρ : ℝ} (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ)
    (hst : ∀ x ∈ s, ∀ y, dist y x ≤ ρ → y ∈ t) (a : E) :
    μ.real s ≤ Nat.card (latticePoints L a t) * ZLattice.covolume L μ := by
  obtain ⟨hi, he⟩ := latticeMean_card L μ hs hm
  have hh := integral_mono hi (integrableOn_const (latticeCell_bounded L).measure_lt_top.ne)
    (fun y => Nat.cast_le.mpr (latticePoints_compare L ht h hst y a))
  rw [setIntegral_const, smul_eq_mul, he, mul_comm] at hh
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)]
  exact hh

theorem sharpLatticeSum {s : Set E} (hs : IsBounded s) (hm : MeasurableSet s)
    {ρ : ℝ} (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ) (a : E) :
    |(Nat.card (latticePoints L a s) : ℝ) * ZLattice.covolume L μ - μ.real s| ≤
      μ.real (cthickening ρ (frontier s)) := by
  let B := cthickening ρ (frontier s)
  have hb : IsBounded B := (hs.closure.subset frontier_subset_closure).cthickening
  have hc : MeasurableSet B := isClosed_cthickening.measurableSet
  rw [abs_sub_le_iff]
  constructor
  · have hh (x : E) (hx : x ∈ s) (y : E) (hy : dist y x ≤ ρ) : y ∈ s ∪ B := by
      by_cases he : y ∈ s
      · exact Or.inl he
      exact Or.inr (mem_boundary_layer (by rwa [dist_comm]) fun e => he (e.mpr hx))
    have hu := latticePoints_upper L μ (hs.union hb) (hm.union hc) h hh a
    exact sub_le_iff_le_add'.mpr (hu.trans (measureReal_union_le _ _))
  · have hh (x : E) (hx : x ∈ s \ B) (y : E) (hy : dist y x ≤ ρ) : y ∈ s := by
      by_contra he
      exact hx.2 (mem_boundary_layer hy fun e => he (e.mp hx.1))
    have hl := latticePoints_lower L μ (hs.subset sdiff_subset) (hm.diff hc) hs h hh a
    have hu : μ.real s ≤ μ.real (s \ B) + μ.real B :=
      (measureReal_mono (show s ⊆ s \ B ∪ B by grind)
        (((hs.subset sdiff_subset).union hb).measure_lt_top.ne)).trans (measureReal_union_le _ _)
    change _ ≤ μ.real B
    linarith

end B0198.Arithmetic
