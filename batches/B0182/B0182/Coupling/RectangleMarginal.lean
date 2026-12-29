module

public import B0182.Coupling.Rectangles

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory

variable {ι J X : Type*} [Finite ι] [Finite J] [MeasurableSpace X] [CountablyGenerated X]

noncomputable def rectangleExtension (e : ι ↪ J) (s : ι → Finset ℕ) (j : J) : Finset ℕ :=
  open Classical in
  if h : j ∈ Set.range e then s (Classical.choose h) else ∅

omit [Finite ι] [Finite J] in
theorem rectangleExtension_apply (e : ι ↪ J) (s : ι → Finset ℕ) (i : ι) :
    rectangleExtension e s (e i) = s i := by
  have h : e i ∈ Set.range e := ⟨i, rfl⟩
  simp only [rectangleExtension, dite_eq_left h, e.injective (Classical.choose_spec h)]

omit [Finite ι] [Finite J] in
theorem preimage_generatorRectangle (e : ι ↪ J) (s : ι → Finset ℕ) :
    (fun c : J → X => c ∘ e) ⁻¹' generatorRectangle X s =
      generatorRectangle X (rectangleExtension e s) := by
  ext c
  simp only [Set.mem_preimage, generatorRectangle, Set.mem_univ_pi, Function.comp_apply]
  constructor
  · intro h j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [rectangleExtension_apply]
      exact h i
    · simp only [rectangleExtension, dite_eq_right hj]
      simp [generatorIntersection]
  · intro h i
    simpa only [rectangleExtension_apply] using h (e i)

omit [Finite J] in
theorem rectangleProbability_map {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω (J → X)}
    [IsMarkovKernel κ] {η : Kernel Ω (ι → X)} [IsMarkovKernel η] (e : ι ↪ J)
    {x : Ω} (h : (κ x).map (fun c => c ∘ e) = η x) (s : ι → Finset ℕ) :
    rectangleProbability κ x (rectangleExtension e s) = rectangleProbability η x s := by
  have hm : Measurable fun c : J → X => c ∘ e :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  apply Subtype.ext
  change (κ x).real (generatorRectangle X (rectangleExtension e s)) =
    (η x).real (generatorRectangle X s)
  rw [← h, measureReal_def, measureReal_def, Measure.map_apply hm
    (measurableSet_generatorRectangle X s), preimage_generatorRectangle]

end B0182
