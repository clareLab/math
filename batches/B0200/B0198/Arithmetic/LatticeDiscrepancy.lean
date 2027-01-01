module

public import B0198.Arithmetic.AffineLattice
public import B0198.Arithmetic.BoundaryVolume

public section

namespace B0198.Arithmetic

open Bornology Metric Module MeasureTheory Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem latticePoints_discrepancy {s : Set E} (hs : IsBounded s) (hm : MeasurableSet s)
    (hf : LinearVolumeBound μ (frontier s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (r : ℝ), 1 ≤ r →
      |(Nat.card (latticePoints L a (r • s)) : ℝ) / r ^ finrank ℝ E -
        μ.real s / ZLattice.covolume L μ| ≤ C / r := by
  obtain ⟨R, hp, hR⟩ := (latticeCell_bounded L).subset_ball_lt 0 0
  obtain ⟨B, hb, hB⟩ := hf
  let V := μ.real (cthickening R (frontier s))
  have hv : 0 ≤ V := measureReal_nonneg
  have hc := ZLattice.covolume_pos L μ
  refine ⟨(B + V) * R / ZLattice.covolume L μ, by positivity, fun a r hr => ?_⟩
  have hr' := one_pos.trans_le hr
  have hd : 0 < r⁻¹ * R := by positivity
  have he : μ.real (cthickening (r⁻¹ * R) (frontier s)) ≤ (B + V) * (r⁻¹ * R) := by
    rcases le_total (r⁻¹ * R) 1 with h | h
    · exact (hB _ hd h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv) hd.le)
    have h' : r⁻¹ * R ≤ R := mul_le_of_le_one_left hp.le (inv_le_one_of_one_le₀ hr)
    have hfin : μ (cthickening R (frontier s)) ≠ ⊤ :=
      (hs.closure.subset frontier_subset_closure).cthickening.measure_lt_top.ne
    exact (measureReal_mono (cthickening_mono h' _) hfin).trans
      ((le_add_of_nonneg_left hb.le).trans (le_mul_of_one_le_right (add_nonneg hb.le hv) h))
  have hl := (latticePoints_error μ L hs hm a hr' (hR.trans ball_subset_closedBall)).trans he
  rw [sub_div' hc.ne', abs_div, abs_of_pos hc, div_right_comm _ _ r]
  apply div_le_div_of_nonneg_right _ hc.le
  exact hl.trans_eq (by ring)

end B0198.Arithmetic
