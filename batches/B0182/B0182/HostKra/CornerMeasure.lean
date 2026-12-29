module

public import B0182.HostKra.CornerCoupling

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

noncomputable def cornerMeasure {n : ℕ} (z : cornerSupport Γ μ n) :
    ProbabilityMeasure (cubeCornerIndices n → X) :=
  (existsUnique_cornerSupport_measure μ E hE hcover herg n z).exists.choose

theorem cornerMeasure_mem_fixedMarginals {n : ℕ} (z : cornerSupport Γ μ n) :
    cornerMeasure μ E hE hcover herg z ∈ fixedMarginals _ μ :=
  (existsUnique_cornerSupport_measure μ E hE hcover herg n z).exists.choose_spec.1

theorem real_translatedGenerator_cornerMeasure {n : ℕ} (z : cornerSupport Γ μ n)
    (j : Γ × (cubeCornerIndices n → Finset ℕ)) :
    (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).real
      (Set.univ.pi (translatedGenerator X j)) = (z.val j.1 j.2).val :=
  (existsUnique_cornerSupport_measure μ E hE hcover herg n z).exists.choose_spec.2 j

theorem cornerMeasure_injective (n : ℕ) :
    Function.Injective (cornerMeasure μ E hE hcover herg (n := n)) := by
  intro z w he
  apply Subtype.ext
  funext γ s
  apply Subtype.ext
  have h := real_translatedGenerator_cornerMeasure μ E hE hcover herg z (γ, s)
  rw [he] at h
  exact h.symm.trans (real_translatedGenerator_cornerMeasure μ E hE hcover herg w (γ, s))

theorem continuous_real_rectangle_cornerMeasure {n : ℕ} (V : cubeCornerIndices n → Set X)
    (hV : ∀ i, MeasurableSet (V i)) :
    Continuous fun z : cornerSupport Γ μ n =>
      (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).real
        (Set.univ.pi V) := by
  refine continuous_real_rectangle_of_coordinates μ
    (fun j : Γ × (cubeCornerIndices n → Finset ℕ) => translatedGenerator X j)
    measurableSet_translatedGenerator _ (cornerMeasure_mem_fixedMarginals μ E hE hcover herg)
    (fun z ν _ he => eq_of_real_translatedGenerator Γ he) ?_ V hV
  intro j
  simp only [real_translatedGenerator_cornerMeasure]
  exact continuous_subtype_val.comp
    ((continuous_apply j.2).comp ((continuous_apply j.1).comp continuous_subtype_val))

theorem cornerMeasure_ae_eq_cornerDistribution {n : ℕ} {π : X → cornerSupport Γ μ n}
    (hπ : ∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates Γ μ n x) :
    ∀ᵐ x ∂(μ : Measure X), (cornerMeasure μ E hE hcover herg (π x) :
      Measure (cubeCornerIndices n → X)) = cornerDistribution Γ μ n x := by
  filter_upwards [hπ, real_translatedGenerator_cornerDistribution (Γ := Γ) μ n] with x hx h
  have he : cornerMeasure μ E hE hcover herg (π x) =
      (⟨cornerDistribution Γ μ n x, inferInstance⟩ :
        ProbabilityMeasure (cubeCornerIndices n → X)) := by
    refine eq_of_real_translatedGenerator Γ fun j => ?_
    rw [real_translatedGenerator_cornerMeasure, hx]
    exact (h j).symm
  exact congrArg ProbabilityMeasure.toMeasure he

theorem real_generatorRectangle_cornerMeasure {n : ℕ} (z : cornerSupport Γ μ n)
    (s : cubeCornerIndices n → Finset ℕ) :
    (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)).real
      (generatorRectangle X s) = (z.val 0 s).val := by
  have he : Set.univ.pi (translatedGenerator X ((0 : Γ), s)) = generatorRectangle X s := by
    ext x
    simp [translatedGenerator, generatorRectangle]
  rw [← he]
  exact real_translatedGenerator_cornerMeasure μ E hE hcover herg z (0, s)

end B0182
