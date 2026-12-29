module

public import B0182.Coupling.ConditionalIndependence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter ProbabilityTheory

variable {Ω : Type*} {A B C : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ν : Measure Ω}

@[instance_reducible]
def relativeCompletion (ν : Measure Ω) (A : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[A] t ∧ s =ᵐ[ν] t
  measurableSet_empty := ⟨∅, MeasurableSet.empty, EventuallyEqSet.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨tᶜ, ht.compl, he.mono fun _ h => not_congr h⟩
  measurableSet_iUnion _ h := by
    choose t ht he using h
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, EventuallyEqSet.countable_iUnion he⟩

theorem le_relativeCompletion (ν : Measure Ω) :
    A ≤ relativeCompletion ν A := fun s hs => ⟨s, hs, EventuallyEqSet.rfl⟩

theorem relativeCompletion_le (h : A ≤ relativeCompletion ν B) :
    relativeCompletion ν A ≤ relativeCompletion ν B := by
  rintro s ⟨t, ht, he⟩
  obtain ⟨u, hu, he'⟩ := h t ht
  exact ⟨u, hu, he.trans he'⟩

theorem relativeCompletion_mono (ν : Measure Ω) (h : A ≤ B) :
    relativeCompletion ν A ≤ relativeCompletion ν B :=
  relativeCompletion_le (h.trans (le_relativeCompletion (A := B) ν))

theorem aestronglyMeasurable_of_relativeCompletion {f : Ω → ℝ}
    (hf : StronglyMeasurable[relativeCompletion ν A] f) : AEStronglyMeasurable[A] f ν := by
  classical
  have hs : ∀ s : @SimpleFunc Ω (relativeCompletion ν A) ℝ, AEStronglyMeasurable[A] s ν := by
    intro s
    refine @SimpleFunc.induction Ω ℝ (relativeCompletion ν A) _
      (fun s => AEStronglyMeasurable[A] s ν) ?_ ?_ s
    · intro a S hS
      obtain ⟨T, hT, he⟩ := hS
      refine ⟨T.indicator fun _ => a, stronglyMeasurable_const.indicator hT, ?_⟩
      filter_upwards [he] with x hx
      change (if x ∈ S then a else 0) = T.indicator (fun _ => a) x
      by_cases h : x ∈ S
      · simp [h, hx.mp h]
      · simp [h, mt hx.mpr h]
    · intro g h _ hg hh
      exact (hg.add hh).congr (ae_of_all _ fun x => by simp)
  let t (k : ℕ) := (hs (hf.approx k)).mk _
  have ht (k : ℕ) : StronglyMeasurable[A] (t k) := (hs _).stronglyMeasurable_mk
  have he : ∀ᵐ x ∂ν, ∀ k, hf.approx k x = t k x := ae_all_iff.2 fun k => (hs _).ae_eq_mk
  have hg : Measurable[A] fun x => limsup (fun k => t k x) atTop :=
    Measurable.limsup fun k => (ht k).measurable
  refine ⟨_, hg.stronglyMeasurable, ?_⟩
  filter_upwards [he] with x hx
  exact ((hf.tendsto_approx x).congr hx).limsup_eq.symm

theorem measurableSet_relativeCompletion_of_indicator {s : Set Ω}
    (h : AEStronglyMeasurable[A] (s.indicator fun _ => (1 : ℝ)) ν) :
    MeasurableSet[relativeCompletion ν A] s := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g ⁻¹' {1}, hg.measurable (measurableSet_singleton _), ?_⟩
  filter_upwards [he] with x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← hx]
  by_cases hs : x ∈ s <;> simp [hs]

theorem le_relativeCompletion_of_condExp_indicator [StandardBorelSpace Ω] [IsFiniteMeasure ν]
    (hA : A ≤ mΩ) (hB : B ≤ A) (hC : C ≤ mΩ)
    (h : ∀ s, MeasurableSet[C] s → AEStronglyMeasurable[B] (ν⟦s | A⟧) ν) :
    A ⊓ relativeCompletion ν (B ⊔ C) ≤ relativeCompletion ν B := by
  intro s hs
  have hsA : MeasurableSet[A] s := inf_le_left (a := A) (b := relativeCompletion ν (B ⊔ C)) s hs
  have hsBC : MeasurableSet[relativeCompletion ν (B ⊔ C)] s :=
    (inf_le_right : A ⊓ relativeCompletion ν (B ⊔ C) ≤ _) s hs
  have hi : Integrable (s.indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const 1).indicator (hA _ hsA)
  have he := condExp_sup_ae_eq_of_condExp_indicator hA hB hC h
    (stronglyMeasurable_const.indicator hsA) hi
  have he' := condExp_of_aestronglyMeasurable' (sup_le (hB.trans hA) hC)
    (aestronglyMeasurable_of_relativeCompletion (stronglyMeasurable_const.indicator hsBC)) hi
  exact measurableSet_relativeCompletion_of_indicator
    ⟨_, stronglyMeasurable_condExp, he'.symm.trans he⟩

end B0182
