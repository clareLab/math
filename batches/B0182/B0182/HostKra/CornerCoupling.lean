module

public import B0182.Coupling.RectangleContinuity
public import B0182.HostKra.CornerSupport

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X]

noncomputable def translatedGenerator (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction Γ X] {ι : Type*} (j : Γ × (ι → Finset ℕ)) (i : ι) : Set X :=
  (j.1 +ᵥ ·) ⁻¹' generatorIntersection X (j.2 i)

theorem measurableSet_translatedGenerator {ι : Type*} (j : Γ × (ι → Finset ℕ)) (i : ι) :
    MeasurableSet (translatedGenerator X j i) :=
  measurable_const_vadd _ (measurableSet_generatorIntersection X _)

omit [MeasurableConstVAdd Γ X] in
theorem eq_of_real_translatedGenerator (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X]
    {ι : Type*} [Finite ι] {ν ρ : ProbabilityMeasure (ι → X)}
    (h : ∀ j : Γ × (ι → Finset ℕ),
      (ν : Measure (ι → X)).real (Set.univ.pi (translatedGenerator X j)) =
        (ρ : Measure (ι → X)).real (Set.univ.pi (translatedGenerator X j))) : ν = ρ := by
  refine ProbabilityMeasure.toMeasure_injective (measure_ext_generatorRectangle fun s => ?_)
  have he : Set.univ.pi (translatedGenerator X ((0 : Γ), s)) = generatorRectangle X s := by
    ext x
    simp [translatedGenerator, generatorRectangle]
  have e := h (0, s)
  rw [he, measureReal_def, measureReal_def] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

variable [Nonempty X] [Countable Γ] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ]

theorem real_translatedGenerator_cornerDistribution (n : ℕ) :
    ∀ᵐ x ∂(μ : Measure X), ∀ j : Γ × (cubeCornerIndices n → Finset ℕ),
      (cornerDistribution Γ μ n x).real (Set.univ.pi (translatedGenerator X j)) =
        (cornerCoordinates Γ μ n x j.1 j.2).val := by
  refine ae_all_iff.2 ?_
  rintro ⟨γ, s⟩
  let R := fun c : cubeCornerIndices n → X => γ +ᵥ c
  have hr : Measurable R := measurable_const_vadd _
  have he : R ⁻¹' generatorRectangle X s = Set.univ.pi (translatedGenerator X (γ, s)) := by
    ext c
    simp only [Set.mem_preimage, generatorRectangle, Set.mem_univ_pi, translatedGenerator]
    rfl
  filter_upwards [map_vadd_cornerDistribution μ n γ] with x hx
  change (cornerDistribution Γ μ n x).real (Set.univ.pi (translatedGenerator X (γ, s))) =
    (cornerDistribution Γ μ n (γ +ᵥ x)).real (generatorRectangle X s)
  rw [← hx, measureReal_def, measureReal_def, Measure.map_apply hr
    (measurableSet_generatorRectangle X s), he]

variable (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (herg : Statements.IsErgodicAction Γ (μ : Measure X))

include hE hcover herg

theorem existsUnique_cornerSupport_measure (n : ℕ) (z : cornerSupport Γ μ n) :
    ∃! ρ : ProbabilityMeasure (cubeCornerIndices n → X), ρ ∈ fixedMarginals _ μ ∧
      ∀ j : Γ × (cubeCornerIndices n → Finset ℕ),
        (ρ : Measure (cubeCornerIndices n → X)).real (Set.univ.pi (translatedGenerator X j)) =
          (z.val j.1 j.2).val := by
  let J := Γ × (cubeCornerIndices n → Finset ℕ)
  let F : cornerCoordinateSpace Γ n → J → ℝ := fun y j => (y j.1 j.2).val
  have hf : Continuous F := continuous_pi fun j =>
    continuous_subtype_val.comp ((continuous_apply j.2).comp (continuous_apply j.1))
  have hc := (isCompact_image_real_rectangles μ (fun j : J => translatedGenerator X j)
    measurableSet_translatedGenerator).isClosed.preimage hf
  have hp := measurable_cornerCoordinates (Γ := Γ) μ n
  have h := Measure.support_subset_of_isClosed (μ := (μ : Measure X).map
    (cornerCoordinates Γ μ n)) hc
  have ha : ∀ᵐ x ∂(μ : Measure X), ∀ i : cubeCornerIndices n,
      (cornerDistribution Γ μ n x).map (fun c => c i) = (μ : Measure X) :=
    ae_all_iff.2 (map_eval_cornerDistribution μ E hE hcover herg n)
  have he := h (by
    refine (ae_map_iff hp.aemeasurable hc.measurableSet).2 ?_
    filter_upwards [ha, real_translatedGenerator_cornerDistribution (Γ := Γ) μ n] with x hx hy
    exact ⟨⟨cornerDistribution Γ μ n x, inferInstance⟩, hx, funext hy⟩) z.property
  obtain ⟨ρ, hρ, hρ'⟩ := he
  refine ⟨ρ, ⟨hρ, congrFun hρ'⟩, ?_⟩
  rintro ν ⟨-, hν⟩
  exact eq_of_real_translatedGenerator Γ fun j => (hν j).trans (congrFun hρ' j).symm

end B0182
