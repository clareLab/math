module

public import B0182.HostKra.CompleteDependence
public import B0182.HostKra.TricubeFaces

@[expose] public section

namespace B0182

open MeasureTheory

attribute [local simp] append_addNat

variable {n : ℕ}

abbrev innerIndices (n : ℕ) := (Set.range (rightFace (n := n)))ᶜ

def tricubeSection (w v : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append v (fun i => w i && !(v i))

theorem tricubeSection_injective (w : Fin n → Bool) : Function.Injective (tricubeSection w) := by
  intro v v' h
  funext i
  simpa [tricubeSection] using congrFun h (Fin.castAdd n i)

theorem isCubeMorphism_tricubeSection (w : Fin n → Bool) : IsCubeMorphism (tricubeSection w) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inr ⟨i, false, fun v => by simp [tricubeSection]⟩
  · cases h : w i
    · exact Or.inl ⟨false, fun v => by simp [tricubeSection, h]⟩
    · exact Or.inr ⟨i, true, fun v => by simp [tricubeSection, h]⟩

theorem tricubeSection_origin (w : Fin n → Bool) :
    tricubeSection w (fun _ => false) = rightFace w := by simp [tricubeSection, rightFace]

theorem tricubeSection_mem_range_rightFace {v w : Fin n → Bool} :
    tricubeSection w v ∈ Set.range rightFace ↔ v = fun _ => false := by
  rw [rightFace_mem_range_iff]
  simp [tricubeSection, funext_iff]

def innerCorner (w : Fin n → Bool) : cubeCornerIndices n ↪ innerIndices n where
  toFun v := ⟨tricubeSection w v.val, fun h => v.property
    (tricubeSection_mem_range_rightFace.1 h)⟩
  inj' _ _ h := Subtype.ext (tricubeSection_injective w (congrArg Subtype.val h))

theorem range_tricubeSection_inter (w : Fin n → Bool) :
    Set.range (tricubeSection w) ∩ Set.range rightFace = {rightFace w} := by
  ext x
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    rw [tricubeSection_mem_range_rightFace.1 h, tricubeSection_origin]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨⟨_, tricubeSection_origin w⟩, Set.mem_range_self _⟩

def tricubeSwap (w : Fin n → Bool) (i : Fin n) : Equiv.Perm (Fin 3) :=
  if w i then Equiv.swap 0 2 else Equiv.refl _

def tricubeLeft (v : Fin n → Bool) : Fin n → Fin 3 := fun i => if v i then 1 else 0
def tricubeRight (v : Fin n → Bool) : Fin n → Fin 3 := fun i => if v i then 2 else 0

theorem tricubeEmbedding_left :
    tricubeEmbedding ∘ tricubeLeft (n := n) = leftFace := by
  funext v j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> cases h : v i <;>
    simp only [Function.comp_apply, tricubeEmbedding, tricubeLeft, leftFace, Fin.append_left,
      Fin.append_right, h] <;> rfl

theorem tricubeEmbedding_right :
    tricubeEmbedding ∘ tricubeRight (n := n) = rightFace := by
  funext v j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> cases h : v i <;>
    simp only [Function.comp_apply, tricubeEmbedding, tricubeRight, rightFace, Fin.append_left,
      Fin.append_right, h] <;> rfl

theorem tricubeEmbedding_swap_left (w : Fin n → Bool) :
    tricubeEmbedding ∘ tricubePermutation (tricubeSwap w) ∘ tricubeLeft = tricubeSection w := by
  funext v j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    cases h : v i <;> cases hw : w i <;>
    simp only [Function.comp_apply, tricubeEmbedding, tricubeLeft, tricubeSection, Fin.append_left,
      Fin.append_right, tricubePermutation, tricubeSwap, h, hw] <;> rfl

theorem range_tricubeSwap_right (w : Fin n → Bool) :
    Set.range (tricubePermutation (tricubeSwap w) ∘ tricubeRight) = Set.range tricubeRight := by
  have he : tricubePermutation (tricubeSwap w) ∘ tricubeRight = tricubeRight ∘ cubeXor w := by
    funext v i
    cases h : v i <;> cases hw : w i <;>
      simp only [Function.comp_apply, tricubeRight, tricubePermutation, tricubeSwap, cubeXor,
        h, hw] <;> rfl
  rw [he, Set.range_comp, (Function.Involutive.surjective (cubeXor_cubeXor w)).range_eq,
    Set.image_univ]

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condIndepIndexSets_tricubeSection (w : Fin n → Bool) :
    CondIndepIndexSets
      (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))
      (Set.range (tricubeSection w)) (Set.range rightFace) := by
  have h := condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover (n + n)
    isLowerSet_range_leftFace isLowerSet_range_rightFace
  rw [← tricubeEmbedding_left, ← tricubeEmbedding_right, Set.range_comp,
    Set.range_comp tricubeEmbedding, condIndepIndexSets_image_iff tricubeEmbedding_injective] at h
  rw [← tricubeEmbedding_swap_left, ← tricubeEmbedding_right, Set.range_comp,
    Set.range_comp tricubeEmbedding, condIndepIndexSets_image_iff tricubeEmbedding_injective,
    ← range_tricubeSwap_right w, Set.range_comp, Set.range_comp (tricubePermutation _),
    condIndepIndexSets_image_iff (tricubePermutation_injective _)]
  exact condIndepIndexSets_of_measure_eq (map_comp_tricubePermutation μ E hE hcover n _) h

end B0182
