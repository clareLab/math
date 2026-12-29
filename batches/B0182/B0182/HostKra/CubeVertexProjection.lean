module

public import B0182.HostKra.TricubeFaces
public import B0182.Coupling.CoordinateProjection

@[expose] public section

namespace B0182

open MeasureTheory

variable {n : ℕ}

theorem tricubeFace_zero :
    tricubeFace (fun _ : Fin n => false) = tricubeOuter (fun _ => false) := by
  funext i
  rfl

theorem range_tricubeOuter_inter_range_tricubeFace :
    Set.range (tricubeEmbedding ∘ tricubeOuter (n := n)) ∩
      Set.range (tricubeEmbedding ∘ tricubeFace (n := n)) =
      {(tricubeEmbedding ∘ tricubeOuter) (fun _ => false)} := by
  ext x
  constructor
  · rintro ⟨⟨v, rfl⟩, ⟨w, hw⟩⟩
    have hv : v = fun _ => false := by
      funext i
      simpa only [Function.comp_apply, tricubeEmbedding_face, tricubeEmbedding_outer,
        Fin.append_left] using (congrFun hw (Fin.castAdd n i)).symm
    rw [hv]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨Set.mem_range_self _, ⟨fun _ => false, congrArg tricubeEmbedding tricubeFace_zero⟩⟩

def tricubeLowerSet (n : ℕ) : Set (Fin (n + n) → Bool) :=
  {v | ∃ i : Fin n, v (Fin.natAdd n i) = false}

theorem isLowerSet_tricubeLowerSet (n : ℕ) : IsLowerSet (tricubeLowerSet n) := by
  intro v u huv hv
  obtain ⟨i, hi⟩ := hv
  have h := huv (Fin.natAdd n i)
  rw [hi] at h
  exact ⟨i, le_bot_iff.1 h⟩

theorem image_tricubeOuter_subset_tricubeLowerSet :
    (tricubeEmbedding ∘ tricubeOuter) '' {fun _ : Fin n => false}ᶜ ⊆ tricubeLowerSet n := by
  rintro _ ⟨v, hv, rfl⟩
  have h : v ≠ fun _ => false := hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨i, ?_⟩
  simp only [Function.comp_apply, tricubeEmbedding_outer, Fin.append_right]
  cases hvi : v i <;> simp_all

theorem tricubeLowerSet_inter_range_tricubeFace :
    tricubeLowerSet n ∩ Set.range (tricubeEmbedding ∘ tricubeFace (n := n)) ⊆
      (tricubeEmbedding ∘ tricubeFace) '' {fun _ => false}ᶜ := by
  rintro _ ⟨⟨i, hi⟩, ⟨v, rfl⟩⟩
  refine ⟨v, ?_, rfl⟩
  change v ≠ fun _ => false
  rintro rfl
  simp only [Function.comp_apply, tricubeEmbedding_face, Fin.append_right] at hi
  contradiction

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem aestronglyMeasurable_condExp_cubeMeasure_zero {g : ((Fin n → Bool) → X) → ℝ}
    (hg : StronglyMeasurable[coordinateSigma {fun _ => false}ᶜ] g)
    (hgi : Integrable g (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) :
    AEStronglyMeasurable[coordinateSigma {fun _ => false}ᶜ]
      ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[g | coordinateSigma {fun _ => false}])
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) :=
  aestronglyMeasurable_condExp_singleton_of_condIndep
    (map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover (n + n) n _
      isCubeMorphism_tricubeFace tricubeEmbedding_face_injective)
    (map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover (n + n) n _
      isCubeMorphism_tricubeOuter tricubeEmbedding_outer_injective)
    (congrArg tricubeEmbedding tricubeFace_zero) range_tricubeOuter_inter_range_tricubeFace
    image_tricubeOuter_subset_tricubeLowerSet tricubeLowerSet_inter_range_tricubeFace
    (condIndepIndexSets_tricubeOuter_tricubeFace μ E hE hcover n)
    (condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover (n + n)
      (isLowerSet_tricubeLowerSet n) isLowerSet_range_tricubeFace) hg hgi

end B0182
