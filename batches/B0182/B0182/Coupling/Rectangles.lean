module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory

variable (X : Type*) [mX : MeasurableSpace X] [CountablyGenerated X]

noncomputable def generatorIntersection (s : Finset ℕ) : Set X :=
  ⋂ i ∈ s, natGeneratingSequence X i

theorem measurableSet_generatorIntersection (s : Finset ℕ) :
    MeasurableSet (generatorIntersection X s) :=
  MeasurableSet.biInter s.countable_toSet fun i _ => measurableSet_natGeneratingSequence i

theorem generateFrom_generatorIntersection :
    generateFrom (Set.range (generatorIntersection X)) = mX := by
  refine le_antisymm (generateFrom_le ?_) ?_
  · rintro _ ⟨s, rfl⟩
    exact measurableSet_generatorIntersection X s
  · refine (generateFrom_natGeneratingSequence X).symm.le.trans (generateFrom_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨{i}, by simp [generatorIntersection]⟩

theorem isPiSystem_generatorIntersection : IsPiSystem (Set.range (generatorIntersection X)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext x
  simp only [generatorIntersection, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
  grind

theorem isCountablySpanning_generatorIntersection :
    IsCountablySpanning (Set.range (generatorIntersection X)) :=
  ⟨fun _ => Set.univ, fun _ => ⟨∅, by simp [generatorIntersection]⟩,
    Set.iUnion_const _⟩

variable {ι : Type*} [Finite ι]

noncomputable def generatorRectangle (s : ι → Finset ℕ) : Set (ι → X) :=
  Set.univ.pi fun i => generatorIntersection X (s i)

theorem measurableSet_generatorRectangle (s : ι → Finset ℕ) :
    MeasurableSet (generatorRectangle X s) :=
  MeasurableSet.univ_pi fun i => measurableSet_generatorIntersection X (s i)

variable {X}

theorem measure_ext_generatorRectangle {ν ρ : Measure (ι → X)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ s : ι → Finset ℕ, ν (generatorRectangle X s) = ρ (generatorRectangle X s)) :
    ν = ρ := by
  let C := fun _ : ι => Set.range (generatorIntersection X)
  have he := generateFrom_eq_pi (C := C) (fun _ => generateFrom_generatorIntersection X)
    (fun _ => isCountablySpanning_generatorIntersection X)
  refine ext_of_generate_finite _ he.symm (IsPiSystem.pi fun _ =>
    isPiSystem_generatorIntersection X) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨t, ht, rfl⟩
  choose s hs using fun i => (show ∃ s, generatorIntersection X s = t i from ht i trivial)
  rw [← funext hs]
  exact h s

variable {Ω : Type*} [MeasurableSpace Ω] (κ : Kernel Ω (ι → X)) [IsMarkovKernel κ]

noncomputable def rectangleProbability (x : Ω) (s : ι → Finset ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(κ x).real (generatorRectangle X s), measureReal_nonneg, by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

theorem measurable_rectangleProbability : Measurable (rectangleProbability κ) :=
  Measurable.of_eval fun s =>
    ((Kernel.measurable_coe κ (measurableSet_generatorRectangle X s)).ennreal_toReal).subtype_mk

theorem measure_eq_of_rectangleProbability_eq {x y : Ω}
    (h : rectangleProbability κ x = rectangleProbability κ y) : κ x = κ y := by
  refine measure_ext_generatorRectangle fun s => ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (congrArg (fun z : Set.Icc (0 : ℝ) 1 => z.val) (congrFun h s))

end B0182
