module

public import B0182.Coupling.FixedMarginals
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace

variable {ι J X Y : Type*} [Finite ι] [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [CompactSpace Y]

theorem isCompact_image_real_rectangles_of_leftInverse (μ : ProbabilityMeasure X)
    {f : X → Y} {g : Y → X} (hf : Measurable f) (hg : Measurable g)
    (hi : Function.LeftInverse g f) (V : J → ι → Set Y) (hV : ∀ j i, IsClopen (V j i)) :
    IsCompact ((fun ρ : ProbabilityMeasure (ι → X) => fun j =>
      (ρ : Measure (ι → X)).real (Set.univ.pi fun i => f ⁻¹' V j i)) '' fixedMarginals ι μ) := by
  let G := fun ρ : ProbabilityMeasure (ι → Y) => fun j =>
    (ρ : Measure (ι → Y)).real (Set.univ.pi (V j))
  have hG : Continuous G := continuous_pi fun j => continuous_real_clopen_rectangle (hV j)
  have hc := (isCompact_fixedMarginals (ι := ι) (μ.map f)).image hG
  rw [← image_fixedMarginals_map μ hf hg hi, Set.image_image] at hc
  have hm : Measurable fun c : ι → X => f ∘ c :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have e : (fun ρ : ProbabilityMeasure (ι → X) => G (ρ.map fun c => f ∘ c)) =
      (fun ρ : ProbabilityMeasure (ι → X) => fun j =>
        (ρ : Measure (ι → X)).real (Set.univ.pi fun i => f ⁻¹' V j i)) := by
    funext ρ j
    have hu := MeasurableSet.univ_pi fun i => (hV j i).isOpen.measurableSet
    simp only [G, measureReal_def, ProbabilityMeasure.map_apply' _ hm.aemeasurable hu]
    rfl
  rwa [e] at hc

variable [Countable J] [StandardBorelSpace X] [Nonempty X]

theorem isCompact_image_real_rectangles (μ : ProbabilityMeasure X) (U : J → ι → Set X)
    (hU : ∀ j i, MeasurableSet (U j i)) :
    IsCompact ((fun ρ : ProbabilityMeasure (ι → X) => fun j =>
      (ρ : Measure (ι → X)).real (Set.univ.pi (U j))) '' fixedMarginals ι μ) := by
  classical
  let f : X → (ℕ → Bool) × (J → ι → Bool) :=
    fun x => (mapNatBool X x, fun j i => decide (x ∈ U j i))
  have hf : Measurable f := by
    refine (measurable_mapNatBool X).prodMk (Measurable.of_eval fun j =>
      Measurable.of_eval fun i => measurable_to_bool ?_)
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.ofPred_mem_eq]
      using hU j i
  have hi : Function.Injective f :=
    fun _ _ h => injective_mapNatBool X (congrArg Prod.fst h)
  have : PolishSpace Bool := inferInstance
  have : PolishSpace (ℕ → Bool) := inferInstance
  have : PolishSpace (ι → Bool) := inferInstance
  have : PolishSpace (J → ι → Bool) := inferInstance
  have : PolishSpace ((ℕ → Bool) × (J → ι → Bool)) := inferInstance
  have : StandardBorelSpace ((ℕ → Bool) × (J → ι → Bool)) := inferInstance
  have he := hf.measurableEmbedding hi
  let V := fun j i => {y : (ℕ → Bool) × (J → ι → Bool) | y.2 j i = true}
  have hV : ∀ j i, IsClopen (V j i) := fun j i =>
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
  have h := isCompact_image_real_rectangles_of_leftInverse μ hf he.measurable_invFun
    he.leftInverse_invFun V hV
  have e : ∀ j, (fun i => f ⁻¹' V j i) = U j := by
    intro j
    ext i x
    simp [V, f]
  simp only [e] at h
  exact h

end B0182
