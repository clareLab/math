module

public import B0182.Coupling.RectangleContinuity
public import B0182.Coupling.Support
public import B0182.Coupling.Rectangles

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

abbrev rectangleSpace (ι : Type*) := (ι → Finset ℕ) → Set.Icc (0 : ℝ) 1

variable {X Y Z ι : Type*} [Finite ι] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [MeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] (ν : ProbabilityMeasure Y)
  (f : Y → Z) (κ : Kernel Y (ι → X)) [IsMarkovKernel κ]

omit [TopologicalSpace Z] [BorelSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [Nonempty X] in
theorem measurable_prod_rectangleProbability (hf : Measurable f) :
    Measurable (fun y => (f y, rectangleProbability κ y)) :=
  hf.prodMk (measurable_rectangleProbability κ)

noncomputable def conditionalSupport : Set (Z × rectangleSpace ι) :=
  ((ν : Measure Y).map fun y => (f y, rectangleProbability κ y)).support

instance : CompactSpace (conditionalSupport ν f κ) :=
  isCompact_iff_compactSpace.1 Measure.isClosed_support.isCompact

omit [Nonempty X] in
theorem image_fst_conditionalSupport (hf : Measurable f) :
    Prod.fst '' conditionalSupport ν f κ = ((ν : Measure Y).map f).support := by
  unfold conditionalSupport
  rw [← support_map_eq_image continuous_fst,
    Measure.map_map measurable_fst (measurable_prod_rectangleProbability f κ hf)]
  rfl

omit [Nonempty X] in
theorem holds_on_conditionalSupport (hf : Measurable f)
    (P : conditionalSupport ν f κ → Prop) (hc : IsClosed {z | P z})
    (ha : ∀ᵐ y ∂(ν : Measure Y), ∀ z : conditionalSupport ν f κ,
      z.val = (f y, rectangleProbability κ y) → P z)
    (z : conditionalSupport ν f κ) : P z := by
  obtain ⟨π, hπ, he⟩ := exists_measurable_support_restriction (ν := (ν : Measure Y))
    (measurable_prod_rectangleProbability f κ hf)
  have hz : z ∈ ((ν : Measure Y).map π).support := by
    rw [support_map_restriction hπ he]
    exact Set.mem_univ _
  refine Measure.support_subset_of_isClosed hc ?_ hz
  refine (ae_map_iff hπ.aemeasurable hc.measurableSet).2 ?_
  filter_upwards [he, ha] with y hy h
  exact h _ hy

variable (μ : ProbabilityMeasure X) (hf : Measurable f)
  (hm : ∀ᵐ y ∂(ν : Measure Y), ∀ i, (κ y).map (fun c => c i) = (μ : Measure X))

include hf hm in
theorem exists_measure_conditionalSupport (z : conditionalSupport ν f κ) :
    ∃ ρ : ProbabilityMeasure (ι → X), ρ ∈ fixedMarginals ι μ ∧ ∀ s,
      (ρ : Measure (ι → X)).real (generatorRectangle X s) = (z.val.2 s).val := by
  let G := fun z : conditionalSupport ν f κ => fun s => (z.val.2 s).val
  have hg : Continuous G := continuous_pi fun s =>
    continuous_subtype_val.comp ((continuous_apply s).comp
      (continuous_snd.comp continuous_subtype_val))
  have hc := (isCompact_image_real_rectangles μ
    (fun s : ι → Finset ℕ => fun i => generatorIntersection X (s i))
    (fun s i => measurableSet_generatorIntersection X (s i))).isClosed.preimage hg
  have h := holds_on_conditionalSupport ν f κ hf _ hc (by
    filter_upwards [hm] with y hy
    intro w hw
    refine ⟨⟨κ y, inferInstance⟩, hy, ?_⟩
    funext s
    unfold G
    rw [hw]
    rfl) z
  obtain ⟨ρ, hρ, he⟩ := h
  exact ⟨ρ, hρ, congrFun he⟩

noncomputable def conditionalMeasure (hf : Measurable f)
    (hm : ∀ᵐ y ∂(ν : Measure Y), ∀ i, (κ y).map (fun c => c i) = (μ : Measure X))
    (z : conditionalSupport ν f κ) :
    ProbabilityMeasure (ι → X) :=
  (exists_measure_conditionalSupport ν f κ μ hf hm z).choose

theorem conditionalMeasure_mem_fixedMarginals (z : conditionalSupport ν f κ) :
    conditionalMeasure ν f κ μ hf hm z ∈ fixedMarginals ι μ :=
  (exists_measure_conditionalSupport ν f κ μ hf hm z).choose_spec.1

theorem conditionalMeasure_eq (z : conditionalSupport ν f κ) (y : Y)
    (h : z.val = (f y, rectangleProbability κ y)) :
    (conditionalMeasure ν f κ μ hf hm z : Measure (ι → X)) = κ y := by
  refine measure_ext_generatorRectangle fun s => ?_
  have e := (exists_measure_conditionalSupport ν f κ μ hf hm z).choose_spec.2 s
  change (conditionalMeasure ν f κ μ hf hm z : Measure (ι → X)).real
    (generatorRectangle X s) = (z.val.2 s).val at e
  rw [h] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

theorem continuous_real_rectangle_conditionalMeasure (V : ι → Set X)
    (hV : ∀ i, MeasurableSet (V i)) :
    Continuous fun z : conditionalSupport ν f κ =>
      (conditionalMeasure ν f κ μ hf hm z : Measure (ι → X)).real (Set.univ.pi V) := by
  refine continuous_real_rectangle_of_coordinates μ
    (fun s : ι → Finset ℕ => fun i => generatorIntersection X (s i))
    (fun s i => measurableSet_generatorIntersection X (s i)) _
    (conditionalMeasure_mem_fixedMarginals ν f κ μ hf hm) ?_ ?_ V hV
  · intro z ρ _ h
    exact ProbabilityMeasure.toMeasure_injective (measure_ext_generatorRectangle fun s =>
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h s))
  · intro s
    have e : (fun z : conditionalSupport ν f κ =>
        (conditionalMeasure ν f κ μ hf hm z : Measure (ι → X)).real (generatorRectangle X s)) =
        fun z => (z.val.2 s).val :=
      funext fun z => (exists_measure_conditionalSupport ν f κ μ hf hm z).choose_spec.2 s
    change Continuous fun z : conditionalSupport ν f κ =>
      (conditionalMeasure ν f κ μ hf hm z : Measure (ι → X)).real (generatorRectangle X s)
    rw [e]
    exact continuous_subtype_val.comp ((continuous_apply s).comp
      (continuous_snd.comp continuous_subtype_val))

end B0182
