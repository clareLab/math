module

public import B0182.Coupling.RelativeCompletion
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Ω Y : Type*} {A B C : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y]
  {ν : Measure Ω} {ρ : Measure Y}

theorem le_relativeCompletion_of_comap (hA : A ≤ mΩ) (hB : B ≤ mΩ) {p : Y → Ω}
    (hp : MeasurePreserving p ρ ν) (h : A.comap p ≤ relativeCompletion ρ (B.comap p)) :
    A ≤ relativeCompletion ν B := by
  intro s hs
  obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := h _ ⟨s, hs, rfl⟩
  refine ⟨t, ht, ?_⟩
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable ((hA s hs).iff (hB t ht))).2 he

theorem le_relativeCompletion_of_indep [StandardBorelSpace Ω] [IsFiniteMeasure ν]
    (hA : A ≤ mΩ) (hB : B ≤ A) (hC : C ≤ mΩ) (h : Indep A C ν) :
    A ⊓ relativeCompletion ν (B ⊔ C) ≤ relativeCompletion ν B := by
  refine le_relativeCompletion_of_condExp_indicator hA hB hC fun s hs => ?_
  exact ⟨_, stronglyMeasurable_const, condExp_indep_eq hC hA
    (stronglyMeasurable_const.indicator hs) h.symm⟩

end B0182
