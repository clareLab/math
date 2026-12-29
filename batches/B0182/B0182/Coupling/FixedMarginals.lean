module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter Topology

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def fixedMarginals (ι : Type*) (μ : ProbabilityMeasure X) : Set (ProbabilityMeasure (ι → X)) :=
  {ρ | ∀ i, (ρ : Measure (ι → X)).map (fun c => c i) = (μ : Measure X)}

theorem mem_fixedMarginals_map {μ : ProbabilityMeasure X} {ρ : ProbabilityMeasure (ι → X)}
    (hρ : ρ ∈ fixedMarginals ι μ) {f : X → Y} (hf : Measurable f) :
    ρ.map (fun c => f ∘ c) ∈ fixedMarginals ι (μ.map f) := by
  have hm : Measurable fun c : ι → X => f ∘ c :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  intro i
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_pi_apply i) hm]
  exact (Measure.map_map hf (measurable_pi_apply i)).symm.trans (congrArg (Measure.map f) (hρ i))

theorem map_comp_leftInverse {μ : ProbabilityMeasure X} {f : X → Y} {g : Y → X}
    (hf : Measurable f) (hg : Measurable g) (hi : Function.LeftInverse g f) :
    (μ.map f).map g = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hg hf, hi.id, Measure.map_id]

theorem image_fixedMarginals_map [Countable ι] (μ : ProbabilityMeasure X)
    [MeasurableEq Y]
    {f : X → Y} {g : Y → X} (hf : Measurable f) (hg : Measurable g)
    (hi : Function.LeftInverse g f) :
    (fun ρ : ProbabilityMeasure (ι → X) => ρ.map (fun c => f ∘ c)) '' fixedMarginals ι μ =
      fixedMarginals ι (μ.map f) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun ρ hρ => mem_fixedMarginals_map hρ hf) ?_
  intro ρ hρ
  have h := mem_fixedMarginals_map hρ hg
  rw [map_comp_leftInverse hf hg hi] at h
  refine ⟨_, h, ?_⟩
  have hfg : ∀ᵐ y ∂(μ.map f : Measure Y), f (g y) = y := by
    refine (ae_map_iff hf.aemeasurable (measurableSet_eq_fun
      (hf.comp hg) measurable_id)).2 ?_
    exact ae_of_all _ fun x => congrArg f (hi x)
  have he : ∀ᵐ c ∂(ρ : Measure (ι → Y)), ∀ i, f (g (c i)) = c i := by
    refine ae_all_iff.2 fun i => ?_
    rw [← hρ i] at hfg
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hfg
  have hm : Measurable fun c : ι → X => f ∘ c :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hm' : Measurable fun c : ι → Y => g ∘ c :=
    Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map hm hm']
  exact (Measure.map_congr (g := id) (he.mono fun c hc => funext hc)).trans Measure.map_id

variable [Finite ι] [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [CompactSpace X]

theorem isCompact_fixedMarginals (μ : ProbabilityMeasure X) :
    IsCompact (fixedMarginals ι μ) := by
  have he : fixedMarginals ι μ = ⋂ i : ι,
      {ρ : ProbabilityMeasure (ι → X) | ρ.map (fun c => c i) = μ} := by
    ext ρ
    simp only [fixedMarginals, Set.mem_ofPred, Set.mem_iInter]
    refine forall_congr' fun i => ?_
    exact ⟨fun h => ProbabilityMeasure.toMeasure_injective h,
      fun h => congrArg ProbabilityMeasure.toMeasure h⟩
  rw [he]
  exact (isClosed_iInter fun i =>
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const).isCompact

omit [CompactSpace X] in
theorem continuous_real_clopen_rectangle {U : ι → Set X} (h : ∀ i, IsClopen (U i)) :
    Continuous fun ρ : ProbabilityMeasure (ι → X) => (ρ : Measure (ι → X)).real
      (Set.univ.pi U) := by
  have he : Set.univ.pi U = ⋂ i, (fun c : ι → X => c i) ⁻¹' U i := by
    ext c
    simp
  have hU : IsClopen (Set.univ.pi U) := by
    rw [he]
    exact isClopen_iInter_of_finite fun i => (h i).preimage (continuous_apply i)
  refine continuous_iff_continuousAt.2 fun ρ => ?_
  have hlim := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (μ := ρ) (μs := id) (L := 𝓝 ρ) tendsto_id hU
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact (NNReal.continuous_coe.tendsto _).comp hlim

end B0182
