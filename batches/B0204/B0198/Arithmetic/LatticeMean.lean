module

public import B0198.Arithmetic.LatticePeriodization
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral

public section

namespace B0198.Arithmetic

open MeasureTheory Metric Set Bornology
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E] in
theorem finite_lattice_shifts {f : E → F} (hf : IsBounded (Function.support f))
    {s : Set E} (hs : IsBounded s) :
    ∃ t : Finset L, ∀ x ∈ s, ∀ z : L, z ∉ t → f (x + z.val) = 0 := by
  obtain ⟨R, _, hR⟩ := hf.subset_ball_lt 0 0
  obtain ⟨B, _, hB⟩ := hs.subset_ball_lt 0 0
  let t := latticePoints_finite L 0 (isBounded_ball (x := 0) (r := R + B))
  refine ⟨t.toFinset, fun x hx z hz => Classical.byContradiction fun he => hz ?_⟩
  apply t.mem_toFinset.mpr
  change dist (0 + z.val) 0 < R + B
  have hh := hR (show x + z.val ∈ Function.support f from he)
  have hc := hB hx
  rw [mem_ball, dist_zero_right] at hh hc
  rw [zero_add, dist_zero_right]
  exact (le_trans (by rw [add_sub_cancel_left]) (norm_sub_le (x + z.val) x)).trans_lt
    (add_lt_add hh hc)

theorem latticeMean {f : E → F} (hf : Integrable f μ) (hb : IsBounded (Function.support f)) :
    (∫ x in latticeCell L, latticeSum L f x ∂μ) = ∫ x, f x ∂μ := by
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  have hd : IsAddFundamentalDomain L (latticeCell L) μ :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ
  have hm : MeasurableSet (latticeCell L) := ZSpan.fundamentalDomain_measurableSet _
  obtain ⟨t, ht⟩ := finite_lattice_shifts L hb (latticeCell_bounded L)
  have he (x : E) (hx : x ∈ latticeCell L) :
      latticeSum L f x = ∑ z ∈ t, f (x + z.val) := by
    apply finsum_eq_sum_of_support_subset
    exact fun z hz => Classical.byContradiction fun h => hz (ht x hx z h)
  rw [setIntegral_congr_fun hm he, integral_finsetSum, hd.integral_eq_tsum'' f hf,
    tsum_eq_sum (s := t)]
  · apply Finset.sum_congr rfl
    intro z _
    apply setIntegral_congr_fun hm
    exact fun x _ => congrArg f (add_comm x z.val)
  · intro z hz
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    change f (z.val + x) = 0
    rw [add_comm]
    exact ht x hx z hz
  · intro z _
    exact ((measurePreserving_add_right μ z.val).integrable_comp_of_integrable hf).integrableOn

end B0198.Arithmetic
