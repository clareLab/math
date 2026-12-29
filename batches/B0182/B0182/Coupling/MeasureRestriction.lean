module

public import B0182.Coupling.RelativeCompletion

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

variable {Ω : Type*} {A B : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {ν ρ : Measure Ω}

def AgreeOn (ν ρ : Measure Ω) (A : MeasurableSpace Ω) : Prop :=
  ∀ s, MeasurableSet[A] s → ν s = ρ s

theorem AgreeOn.mono (h : AgreeOn ν ρ A) (hle : B ≤ A) : AgreeOn ν ρ B :=
  fun s hs => h s (hle s hs)

theorem AgreeOn.integral_eq (h : AgreeOn ν ρ A) (hA : A ≤ mΩ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[A] f) :
    ∫ x, f x ∂ν = ∫ x, f x ∂ρ := by
  have he : ν.trim hA = ρ.trim hA := by
    refine @Measure.ext Ω A _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hA hs, trim_measurableSet_eq hA hs, h s hs]
  rw [integral_trim hA hf, integral_trim hA hf, he]

theorem AgreeOn.of_relativeCompletion (h : AgreeOn ν ρ A)
    (hle : B ≤ relativeCompletion (ν + ρ) A) : AgreeOn ν ρ B := by
  intro s hs
  obtain ⟨t, ht, he⟩ := hle s hs
  have e := ae_add_measure_iff.1 he
  exact (measure_congr e.1).trans ((h t ht).trans (measure_congr e.2).symm)

theorem AgreeOn.of_comap {Y : Type*} [MeasurableSpace Y] {p : Ω → Y}
    (hp : Measurable p) (h : AgreeOn ν ρ (MeasurableSpace.comap p inferInstance)) :
    ν.map p = ρ.map p := by
  ext s hs
  rw [Measure.map_apply hp hs, Measure.map_apply hp hs]
  exact h _ ⟨s, hs, rfl⟩

theorem agreeOn_sup [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (h : ∀ s t, MeasurableSet[A] s → MeasurableSet[B] t → ν (s ∩ t) = ρ (s ∩ t)) :
    AgreeOn ν ρ (A ⊔ B) := by
  have hm := sup_le hA hB
  refine MeasurableSpace.induction_on_inter (C := fun s _ => ν s = ρ s)
    (generateFrom_inter_measurableSets A B).symm (isPiSystem_inter_measurableSets _ _)
    (by simp) ?_ ?_ ?_
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact h s t hs ht
  · intro s hs ih
    rw [prob_compl_eq_one_sub (hm s hs), prob_compl_eq_one_sub (hm s hs), ih]
  · intro f hd hf ih
    rw [measure_iUnion hd (fun i => hm _ (hf i)), measure_iUnion hd (fun i => hm _ (hf i))]
    exact tsum_congr ih

end B0182
