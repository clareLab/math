module

public import B0198.Arithmetic.LatticeMean

public section

namespace B0198.Arithmetic

open MeasureTheory Metric Set Bornology
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ F] in
theorem integrableOn_latticeSum {f : E → F} (hf : Integrable f μ)
    (hb : IsBounded (Function.support f)) : IntegrableOn (latticeSum L f) (latticeCell L) μ := by
  obtain ⟨t, ht⟩ := finite_lattice_shifts L hb (latticeCell_bounded L)
  let g (x : E) := ∑ z ∈ t, f (x + z.val)
  have he : EqOn (latticeSum L f) g (latticeCell L) := by
    intro x hx
    apply finsum_eq_sum_of_support_subset
    exact fun z hz => Classical.byContradiction fun h => hz (ht x hx z h)
  rw [integrableOn_congr_fun he (ZSpan.fundamentalDomain_measurableSet _)]
  exact integrable_finsetSum _ fun z _ =>
    ((measurePreserving_add_right μ z.val).integrable_comp_of_integrable hf).integrableOn

theorem latticeMean_card {s : Set E} (hs : IsBounded s) (hm : MeasurableSet s) :
    IntegrableOn (fun x => (Nat.card (latticePoints L x s) : ℝ)) (latticeCell L) μ ∧
    (∫ x in latticeCell L, (Nat.card (latticePoints L x s) : ℝ) ∂μ) = μ.real s := by
  let f := s.indicator fun _ => (1 : ℝ)
  have hi : Integrable f μ :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hs.measure_lt_top.ne)
  have hb : IsBounded (Function.support f) := hs.subset (support_indicator_subset)
  have he : (fun x => (Nat.card (latticePoints L x s) : ℝ)) = latticeSum L f := by
    funext x
    let t := latticePoints_finite L x hs
    rw [latticeSum, finsum_eq_sum_of_support_subset (s := t.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
        (fun z hz => indicator_of_mem (show x + z.val ∈ s from t.mem_toFinset.mp hz) _),
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
        Set.Finite.coe_toFinset, Nat.card_coe_set_eq]
    · exact fun z hz => t.mem_toFinset.mpr (support_indicator_subset hz)
  rw [he, latticeMean L μ hi hb]
  exact ⟨integrableOn_latticeSum L μ hi hb, integral_indicator_one hm⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem latticePoints_compare {s t : Set E} (ht : IsBounded t)
    {ρ : ℝ} (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ)
    (hst : ∀ x ∈ s, ∀ y, dist y x ≤ ρ → y ∈ t) (x y : E) :
    Nat.card (latticePoints L x s) ≤ Nat.card (latticePoints L y t) := by
  have := (latticePoints_finite L y ht).to_subtype
  obtain ⟨w, hw⟩ := h (x - y)
  have he (z : latticePoints L x s) : z.val + w ∈ latticePoints L y t := by
    apply hst _ z.property
    rw [dist_comm, dist_eq_norm, Submodule.coe_add,
      show x + z.val.val - (y + (z.val.val + w.val)) = x - y - w.val by abel]
    exact hw
  exact Nat.card_le_card_of_injective (fun z => (⟨_, he z⟩ : latticePoints L y t))
    (fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)))

theorem latticePoints_upper {s t : Set E} (ht : IsBounded t) (hm : MeasurableSet t)
    {ρ : ℝ} (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ)
    (hst : ∀ x ∈ s, ∀ y, dist y x ≤ ρ → y ∈ t) (a : E) :
    Nat.card (latticePoints L a s) * ZLattice.covolume L μ ≤ μ.real t := by
  obtain ⟨hi, he⟩ := latticeMean_card L μ ht hm
  have hh := integral_mono (integrableOn_const (latticeCell_bounded L).measure_lt_top.ne)
    hi (fun y => Nat.cast_le.mpr (latticePoints_compare L ht h hst a y))
  rw [setIntegral_const, smul_eq_mul, he, mul_comm] at hh
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)]
  exact hh

end B0198.Arithmetic
