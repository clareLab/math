module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0175

open MeasureTheory Topology TopologicalSpace

section Topological

variable {Ω : Type*} [AddCommGroup Ω] [TopologicalSpace Ω] [IsTopologicalAddGroup Ω]
  [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem exists_haarMeasure (X : AddSubgroup Ω) (hX : IsClosed (X : Set Ω)) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ X = 1 ∧ ∀ y ∈ X, μ.map (· + y) = μ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  have : Nonempty X := ⟨0⟩
  have hν : Measure.addHaarMeasure (⊤ : PositiveCompacts X) Set.univ = 1 := by
    have h := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts X))
    rwa [PositiveCompacts.coe_top] at h
  have : IsProbabilityMeasure (Measure.addHaarMeasure (⊤ : PositiveCompacts X)) := ⟨hν⟩
  have hval : Measurable (Subtype.val : X → Ω) := measurable_subtype_coe
  refine ⟨(Measure.addHaarMeasure (⊤ : PositiveCompacts X)).map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hval hX.measurableSet]
    have hpre : (Subtype.val : X → Ω) ⁻¹' (X : Set Ω) = Set.univ :=
      Set.eq_univ_of_forall fun z => z.2
    rw [hpre, hν]
  · intro y hy
    rw [Measure.map_map (continuous_add_const y).measurable hval]
    have hcomp : (fun z : Ω => z + y) ∘ Subtype.val =
        Subtype.val ∘ (fun z : X => (⟨y, hy⟩ : X) + z) := by
      funext z
      exact add_comm (z : Ω) y
    rw [hcomp, ← Measure.map_map hval (continuous_const_add _).measurable,
      map_add_left_eq_self]

end Topological

variable {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] [MeasurableAdd Ω]
  {X : AddSubgroup Ω} {μ : Measure Ω}

theorem measure_preimage_add_eq (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {y : Ω} (hy : y ∈ X)
    {S : Set Ω} (hS : MeasurableSet S) : μ ((· + y) ⁻¹' S) = μ S := by
  rw [← Measure.map_apply (measurable_add_const y) hS, hinv y hy]

theorem measure_eq_zero_of_relIndex_eq_zero [IsProbabilityMeasure μ]
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {H : AddSubgroup Ω} (hH : MeasurableSet (H : Set Ω))
    (hHX : H.relIndex X = 0) : μ H = 0 := by
  have h0 : Nat.card (X ⧸ H.addSubgroupOf X) = 0 := hHX
  have : Infinite (X ⧸ H.addSubgroupOf X) := by
    rcases Nat.card_eq_zero.mp h0 with h | h
    · exact (h.false (QuotientAddGroup.mk 0)).elim
    · exact h
  let e := Infinite.natEmbedding (X ⧸ H.addSubgroupOf X)
  let x : ℕ → X := fun k => (e k).out
  have hx : ∀ k, (QuotientAddGroup.mk (x k) : X ⧸ H.addSubgroupOf X) = e k :=
    fun k => Quotient.out_eq (e k)
  let C : ℕ → Set Ω := fun k => (· + -((x k : X) : Ω)) ⁻¹' (H : Set Ω)
  have hHm : MeasurableSet (H : Set Ω) := hH
  have hCm : ∀ k, MeasurableSet (C k) :=
    fun k => measurable_add_const _ hHm
  have hCμ : ∀ k, μ (C k) = μ H :=
    fun k => measure_preimage_add_eq hinv (neg_mem (x k).2) hHm
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun z hzk hzl => hkl (e.injective ?_)
    rw [← hx k, ← hx l, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have h : z + -((x k : X) : Ω) - (z + -((x l : X) : Ω)) ∈ H := H.sub_mem hzk hzl
    have heq : z + -((x k : X) : Ω) - (z + -((x l : X) : Ω)) =
        -((x k : X) : Ω) + (x l : Ω) := by
      abel
    rw [heq] at h
    simpa using h
  have hsum : ∑' k, μ (C k) ≤ 1 := by
    rw [← measure_iUnion hdisj hCm]
    exact prob_le_one
  simp only [hCμ] at hsum
  by_contra hne
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum
  exact ENNReal.one_ne_top (top_le_iff.mp hsum)

theorem measure_fibre_eq_inv_card [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {Q : Type*} [AddCommGroup Q] [Finite Q] (ρ : Ω →+ Q)
    (hρ : ∀ q, MeasurableSet (ρ ⁻¹' {q})) {q : Q} (hq : q ∈ ρ '' (X : Set Ω)) :
    μ (ρ ⁻¹' {q}) = (Nat.card (ρ '' (X : Set Ω)) : ENNReal)⁻¹ := by
  classical
  have heq : ∀ q' ∈ ρ '' (X : Set Ω), μ (ρ ⁻¹' {q'}) = μ (ρ ⁻¹' {q}) := by
    rintro q' ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hq
    rw [← measure_preimage_add_eq hinv (X.sub_mem hb ha) (hρ (ρ b))]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, map_sub]
    constructor
    · intro h
      calc ρ z = ρ z + (ρ b - ρ a) - (ρ b - ρ a) := by abel
        _ = ρ b - (ρ b - ρ a) := by rw [h]
        _ = ρ a := by abel
    · intro h
      rw [h]
      abel
  have himf : (ρ '' (X : Set Ω)).Finite := Set.toFinite _
  set I := himf.toFinset with hI
  have hsum : ∑ q' ∈ I, μ (ρ ⁻¹' {q'}) = 1 := by
    rw [← measure_biUnion_finset (s := I) (f := fun q' => ρ ⁻¹' {q'})
      (fun a _ b _ hab => Set.disjoint_left.mpr fun z ha hb =>
      hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb)))
      fun q' _ => hρ q']
    refine le_antisymm prob_le_one ?_
    rw [← hμX]
    refine measure_mono fun z hz => Set.mem_iUnion₂.mpr ⟨ρ z, ?_, rfl⟩
    rw [hI, Set.Finite.mem_toFinset]
    exact ⟨z, hz, rfl⟩
  rw [Finset.sum_congr rfl fun q' hq' => heq q' ((Set.Finite.mem_toFinset himf).mp hq'),
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (I.card : ENNReal) = Nat.card (ρ '' (X : Set Ω)) := by
    rw [hI, ← Nat.card_eq_card_finite_toFinset]
  rw [hcard, mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

end B0175
