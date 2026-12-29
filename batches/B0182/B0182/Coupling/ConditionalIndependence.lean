module

public import B0182.Coupling.IndexSets

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ν : Measure Ω} [IsFiniteMeasure ν] {A B C : MeasurableSpace Ω}

theorem condIndep_sup_of_condExp_indicator (hA : A ≤ mΩ) (hB : B ≤ A) (hC : C ≤ mΩ)
    (h : ∀ s, MeasurableSet[C] s → AEStronglyMeasurable[B] (ν⟦s | A⟧) ν) :
    CondIndep B A (B ⊔ C) (hB.trans hA) ν := by
  have hB' := hB.trans hA
  refine condIndep_of_condExp_ae_eq _ hA (sup_le hB' hC) hB
    (isPiSystem_inter_measurableSets B C) (generateFrom_inter_measurableSets B C).symm ?_ ?_
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    exact ((le_sup_left : B ≤ B ⊔ C) b hb).inter ((le_sup_right : C ≤ B ⊔ C) c hc)
  rintro _ ⟨b, c, hb, hc, rfl⟩
  refine condExp_ae_eq_of_aestronglyMeasurable hA hB ?_
  have hbi : StronglyMeasurable[B] (b.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hb
  have hci : Integrable (c.indicator fun _ => (1 : ℝ)) ν :=
    (integrable_const 1).indicator (hC c hc)
  rw [indicator_inter_one_eq_mul]
  have e := condExp_mul_of_stronglyMeasurable_left (hbi.mono hB)
    (integrable_indicator_one_mul (hB' b hb) hci) hci
  exact (hbi.aestronglyMeasurable.mul (h c hc)).congr e.symm

theorem condExp_sup_ae_eq_of_condExp_indicator (hA : A ≤ mΩ) (hB : B ≤ A) (hC : C ≤ mΩ)
    (h : ∀ s, MeasurableSet[C] s → AEStronglyMeasurable[B] (ν⟦s | A⟧) ν)
    {f : Ω → ℝ} (hf : StronglyMeasurable[A] f) (hi : Integrable f ν) :
    ν[f | B ⊔ C] =ᵐ[ν] ν[f | B] :=
  condExp_ae_eq_of_condIndep (hB.trans hA) hA (sup_le (hB.trans hA) hC) le_sup_left
    (condIndep_sup_of_condExp_indicator (mΩ := mΩ) hA hB hC h) hf hi

end B0182
