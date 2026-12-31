module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section

namespace B0198.Arithmetic

open Bornology MeasureTheory Metric Module Set ZSpan
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

noncomputable def latticeCell : Set E :=
  fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)

theorem latticeCell_bounded : IsBounded (latticeCell L) :=
  fundamentalDomain_isBounded _

theorem latticeCell_unique (y : E) :
    ∃! x : L, y - x.val ∈ latticeCell L := by
  have h := exist_unique_vadd_mem_fundamentalDomain
    ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ) y
  rw [Basis.ofZLatticeBasis_span] at h
  obtain ⟨x, hx, hu⟩ := h
  change x.val + y ∈ latticeCell L at hx
  refine ⟨-x, by simpa [sub_eq_add_neg, add_comm] using hx, ?_⟩
  intro z hz
  have he : -z = x := hu (-z) (by
    change -z.val + y ∈ latticeCell L
    simpa [sub_eq_add_neg, add_comm] using hz)
  exact neg_eq_iff_eq_neg.mp he

def latticePoints (a : E) (s : Set E) : Set L :=
  {x | a + x.val ∈ s}

theorem latticePoints_finite (a : E) {s : Set E} (hs : IsBounded s) :
    (latticePoints L a s).Finite := by
  have h := setFinite_inter ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
    ((isometry_add_left a).antilipschitzWith.isBounded_preimage hs)
  rw [Basis.ofZLatticeBasis_span] at h
  exact Set.Finite.of_finite_image (f := (Subtype.val : L → E))
    (h.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, x.property⟩))
    Subtype.val_injective.injOn

noncomputable def cellUnion (a : E) (s : Set E) : Set E :=
  ⋃ x : latticePoints L a s, {y : E | y - (a + x.val.val) ∈ latticeCell L}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cellUnion_volume (a : E) {s : Set E} (hs : IsBounded s) :
    MeasurableSet (cellUnion L a s) ∧ μ (cellUnion L a s) ≠ ⊤ ∧
    μ.real (cellUnion L a s) = Nat.card (latticePoints L a s) * ZLattice.covolume L μ := by
  classical
  let _ := (latticePoints_finite L a hs).fintype
  let f := fun x : latticePoints L a s => {y : E | y - (a + x.val.val) ∈ latticeCell L}
  have hm : MeasurableSet (latticeCell L) := fundamentalDomain_measurableSet _
  have hf (x) : MeasurableSet (f x) := hm.preimage (measurable_id.sub_const _)
  have he (x) : μ (f x) = μ (latticeCell L) := by
    simp only [f, sub_eq_neg_add]
    exact measure_preimage_vadd μ (-(a + x.val.val)) (latticeCell L)
  have hn (x) : μ (f x) ≠ ⊤ := by
    rw [he]
    exact (latticeCell_bounded L).measure_lt_top.ne
  have hd : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    apply hij
    apply Subtype.ext
    apply (latticeCell_unique L (y - a)).unique
    · exact (sub_add_eq_sub_sub y a i.val.val) ▸ (show y - (a + i.val.val) ∈ _ from hi)
    · exact (sub_add_eq_sub_sub y a j.val.val) ▸ (show y - (a + j.val.val) ∈ _ from hj)
  refine ⟨MeasurableSet.iUnion hf, ?_, ?_⟩
  · rw [cellUnion, measure_iUnion hd hf, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun x _ => hn x)
  · rw [cellUnion, measureReal_iUnion_fintype hd hf hn,
      ZLattice.covolume_eq_measure_fundamentalDomain L μ
        (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) μ)]
    simp [measureReal_def, he, Nat.card_eq_fintype_card, latticeCell]

end B0198.Arithmetic
