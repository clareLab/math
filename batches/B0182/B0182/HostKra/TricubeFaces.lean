module

public import B0182.HostKra.TricubeMeasure
public import B0182.HostKra.CubeLowerSet

@[expose] public section

namespace B0182

open MeasureTheory

variable {n : ℕ}

def tricubeFace (v : Fin n → Bool) : Fin n → Fin 3 := fun i => if v i then 0 else 2

def tricubeReflection (n : ℕ) : (Fin n → Fin 3) → Fin n → Fin 3 :=
  tricubePermutation fun _ => Equiv.swap 0 2

theorem tricubeEmbedding_face (v : Fin n → Bool) :
    tricubeEmbedding (tricubeFace v) = Fin.append (fun _ : Fin n => false) (fun i => !(v i)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    cases h : v i <;> simp only [tricubeEmbedding, Fin.append_left, Fin.append_right,
      tricubeFace, h] <;> rfl

theorem tricubeEmbedding_reflection_face (v : Fin n → Bool) :
    tricubeEmbedding (tricubeReflection n (tricubeFace v)) =
      Fin.append (fun _ : Fin n => false) v := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    cases h : v i <;> simp only [tricubeEmbedding, Fin.append_left, Fin.append_right,
      tricubeReflection, tricubePermutation, tricubeFace, h] <;> rfl

theorem tricubeEmbedding_reflection_outer (v : Fin n → Bool) :
    tricubeEmbedding (tricubeReflection n (tricubeOuter v)) =
      Fin.append v (fun _ : Fin n => false) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    cases h : v i <;> simp only [tricubeEmbedding, Fin.append_left, Fin.append_right,
      tricubeReflection, tricubePermutation, tricubeOuter, h] <;> rfl

theorem isCubeMorphism_tricubeFace :
    IsCubeMorphism (tricubeEmbedding ∘ tricubeFace (n := n)) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · exact Or.inl ⟨false, fun v => by simp [tricubeEmbedding_face]⟩
  · exact Or.inr ⟨i, true, fun v => by
      simp only [Function.comp_apply, tricubeEmbedding_face, Fin.append_right]
      cases v i <;> rfl⟩

theorem tricubeEmbedding_face_injective :
    Function.Injective (tricubeEmbedding ∘ tricubeFace (n := n)) := by
  intro v w h
  funext i
  have e := congrFun h (Fin.natAdd n i)
  simp only [Function.comp_apply, tricubeEmbedding_face, Fin.append_right] at e
  simpa using e

theorem isLowerSet_range_tricubeFace :
    IsLowerSet (Set.range (tricubeEmbedding ∘ tricubeFace (n := n))) := by
  rintro _ u hu ⟨v, rfl⟩
  refine ⟨fun i => !(u (Fin.natAdd n i)), ?_⟩
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · have h := hu (Fin.castAdd n i)
    simp only [Function.comp_apply, tricubeEmbedding_face, Fin.append_left] at h ⊢
    exact (le_bot_iff.1 h).symm
  · simp only [Function.comp_apply, tricubeEmbedding_face, Fin.append_right, Bool.not_not]

theorem isLowerSet_range_tricubeReflection_face :
    IsLowerSet (Set.range (tricubeEmbedding ∘ tricubeReflection n ∘ tricubeFace)) := by
  rintro _ u hu ⟨v, rfl⟩
  refine ⟨fun i => u (Fin.natAdd n i), ?_⟩
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · have h := hu (Fin.castAdd n i)
    simp only [Function.comp_apply, tricubeEmbedding_reflection_face, Fin.append_left] at h ⊢
    exact (le_bot_iff.1 h).symm
  · simp only [Function.comp_apply, tricubeEmbedding_reflection_face, Fin.append_right]

theorem isLowerSet_range_tricubeReflection_outer :
    IsLowerSet (Set.range (tricubeEmbedding ∘ tricubeReflection n ∘ tricubeOuter)) := by
  rintro _ u hu ⟨v, rfl⟩
  refine ⟨fun i => u (Fin.castAdd n i), ?_⟩
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [tricubeEmbedding_reflection_outer]
  · have h := hu (Fin.natAdd n i)
    simp only [Function.comp_apply, tricubeEmbedding_reflection_outer, Fin.append_right] at h ⊢
    exact (le_bot_iff.1 h).symm

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem condIndepIndexSets_tricubeOuter_tricubeFace (n : ℕ) :
    CondIndepIndexSets (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))
      (Set.range (tricubeEmbedding ∘ tricubeOuter (n := n)))
      (Set.range (tricubeEmbedding ∘ tricubeFace (n := n))) := by
  have hc := condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover (n + n)
    (isLowerSet_range_tricubeReflection_outer (n := n))
    (isLowerSet_range_tricubeReflection_face (n := n))
  have hr : Function.Injective (tricubeReflection n) := tricubePermutation_injective _
  rw [Set.range_comp, Set.range_comp tricubeEmbedding, condIndepIndexSets_image_iff
    tricubeEmbedding_injective] at hc
  change CondIndepIndexSets (tricubeMeasure Γ μ n) _ _ at hc
  rw [Set.range_comp, Set.range_comp (tricubeReflection n),
    condIndepIndexSets_image_iff hr] at hc
  have he : (tricubeMeasure Γ μ n).map (fun c => c ∘ tricubeReflection n) =
      tricubeMeasure Γ μ n := map_comp_tricubePermutation μ E hE hcover n _
  rw [Set.range_comp, Set.range_comp tricubeEmbedding,
    condIndepIndexSets_image_iff tricubeEmbedding_injective]
  exact condIndepIndexSets_of_measure_eq he.symm hc

end B0182
