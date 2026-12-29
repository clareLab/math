module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace B0182

open MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y]

omit [SecondCountableTopology X] in
theorem mapsTo_support_map {μ : Measure X} {f : X → Y} (hf : Continuous f) :
    Set.MapsTo f μ.support (μ.map f).support := by
  apply Measure.support_subset_of_isClosed (Measure.isClosed_support.preimage hf)
  exact ae_of_ae_map hf.measurable.aemeasurable Measure.support_mem_ae

theorem support_map_eq_image [CompactSpace X] [T2Space Y] {μ : Measure X} {f : X → Y}
    (hf : Continuous f) : (μ.map f).support = f '' μ.support := by
  have hc : IsClosed (f '' μ.support) := (Measure.isClosed_support.isCompact.image hf).isClosed
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed hc ?_)
    (mapsTo_support_map hf).image_subset
  refine (ae_map_iff hf.measurable.aemeasurable hc.measurableSet).2 ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact Set.mem_image_of_mem f hx

section Restriction

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {π : Ω → X}

theorem exists_measurable_support_restriction (hπ : Measurable π) :
    ∃ r : Ω → (ν.map π).support, Measurable r ∧
      ∀ᵐ x ∂ν, (r x).val = π x := by
  have ha : ∀ᵐ x ∂ν, π x ∈ (ν.map π).support :=
    ae_of_ae_map hπ.aemeasurable Measure.support_mem_ae
  have : Nonempty (ν.map π).support := ⟨⟨π ha.exists.choose, ha.exists.choose_spec⟩⟩
  have he := MeasurableEmbedding.subtype_coe
    (Measure.isClosed_support (μ := ν.map π)).measurableSet
  refine ⟨he.invFun ∘ π, he.measurable_invFun.comp hπ, ?_⟩
  filter_upwards [ha] with x hx
  exact congrArg Subtype.val (he.leftInverse_invFun ⟨π x, hx⟩)

omit [IsProbabilityMeasure ν] in
theorem support_map_restriction [CompactSpace X] [T2Space X]
    {r : Ω → (ν.map π).support} (hr : Measurable r) (he : ∀ᵐ x ∂ν, (r x).val = π x) :
    (ν.map r).support = Set.univ := by
  have : CompactSpace (ν.map π).support :=
    isCompact_iff_compactSpace.1 Measure.isClosed_support.isCompact
  have h := support_map_eq_image (μ := ν.map r)
    (continuous_subtype_val (p := fun y => y ∈ (ν.map π).support))
  have e : Subtype.val ∘ r =ᵐ[ν] π := he
  rw [Measure.map_map measurable_subtype_coe hr, Measure.map_congr e] at h
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, hy, heq⟩ := h.subset x.property
  exact (Subtype.ext heq : y = x) ▸ hy

end Restriction

end B0182
