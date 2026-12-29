module

public import B0058.Nilspace.Simplicial

@[expose] public section

namespace B0058

open Function Finset

def finAdd (a b : Fin 2) : Fin 3 :=
  ⟨a + b, by have := a.isLt; have := b.isLt; omega⟩

@[simp] theorem finAdd_zero_zero : finAdd 0 0 = 0 := rfl

@[simp] theorem finAdd_zero_one : finAdd 0 1 = 1 := rfl

@[simp] theorem finAdd_one_zero : finAdd 1 0 = 1 := rfl

@[simp] theorem finAdd_one_one : finAdd 1 1 = 2 := rfl

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tricube_mem (G : (ι → Fin 3) → X)
    (hG : ∀ ε : ι → Fin 2, (fun v => G (fun i => finAdd (ε i) (v i))) ∈ N.cubeOn ι) :
    (fun v => G (fun i => finAdd (v i) (v i))) ∈ N.cubeOn ι := by
  classical
  have hf : ∀ T : Finset (ι ⊕ ι), (∀ i, ¬ (Sum.inl i ∈ T ∧ Sum.inr i ∈ T)) →
      (fun u : ι ⊕ ι → Fin 2 => G (fun i =>
        if u (Sum.inl i) = 1 then 0 else if u (Sum.inr i) = 1 then 2 else 1)) ∘ faceProj T
        ∈ N.cubeOn (ι ⊕ ι) := by
    intro T hT
    have hφ : IsDiscreteCubeMorphism (fun (u : ι ⊕ ι → Fin 2) (i : ι) =>
        if Sum.inr i ∈ T then u (Sum.inr i)
        else if Sum.inl i ∈ T then Fin.rev (u (Sum.inl i)) else 1) := by
      refine IsDiscreteCubeMorphism.of_forall fun i => ?_
      by_cases h1 : Sum.inr i ∈ T
      · exact Or.inr ⟨Sum.inr i, fun x => x, fun u => by simp [h1]⟩
      · by_cases h2 : Sum.inl i ∈ T
        · exact Or.inr ⟨Sum.inl i, Fin.rev, fun u => by simp [h1, h2]⟩
        · exact Or.inl ⟨1, fun u => by simp [h1, h2]⟩
    have h := comp_mem_cubeOn (hG fun i => if Sum.inr i ∈ T then 1 else 0) hφ
    convert h using 1
    funext u
    simp only [Function.comp_apply]
    congr 1
    funext i
    by_cases h1 : Sum.inr i ∈ T
    · have h2 : Sum.inl i ∉ T := fun h => hT i ⟨h, h1⟩
      rcases fin_two_cases (u (Sum.inr i)) with h | h <;> simp [faceProj, h1, h2, h]
    · by_cases h2 : Sum.inl i ∈ T
      · rcases fin_two_cases (u (Sum.inl i)) with h | h <;> simp [faceProj, h1, h2, h]
      · simp [faceProj, h1, h2]
  obtain ⟨c, hc, hcf⟩ := exists_cube_of_downward_closed
    (fun T : Finset (ι ⊕ ι) => ∀ i, ¬ (Sum.inl i ∈ T ∧ Sum.inr i ∈ T))
    (fun S T hTS hS i hi => hS i ⟨hTS hi.1, hTS hi.2⟩) _ hf
  have hω : IsDiscreteCubeMorphism
      (fun v : ι → Fin 2 => Sum.elim (fun i => Fin.rev (v i)) v) := by
    refine IsDiscreteCubeMorphism.of_forall fun j => ?_
    rcases j with i | i
    · exact Or.inr ⟨i, Fin.rev, fun _ => rfl⟩
    · exact Or.inr ⟨i, fun x => x, fun _ => rfl⟩
  have h := comp_mem_cubeOn hc hω
  convert h using 1
  funext v
  simp only [Function.comp_apply]
  rw [hcf]
  · congr 1
    funext i
    rcases fin_two_cases (v i) with h | h <;> simp [h]
  · intro i hi
    simp only [mem_support, Sum.elim_inl, Sum.elim_inr] at hi
    rcases fin_two_cases (v i) with h | h <;> simp [h] at hi

theorem tricube_mem_partial (P : ι → Prop) [DecidablePred P] (G : (ι → Fin 3) → X)
    (hG : ∀ ε : ι → Fin 2, (∀ i, P i → ε i = 0) →
      (fun v => G (fun i => finAdd (ε i) (v i))) ∈ N.cubeOn ι) :
    (fun v => G (fun i => finAdd (if P i then 0 else v i) (v i))) ∈ N.cubeOn ι := by
  have key := tricube_mem (N := N) (fun t => G (fun i => if P i ∧ t i = 2 then 1 else t i))
    (fun ε => by
      have hφ : IsDiscreteCubeMorphism
          (fun (v : ι → Fin 2) (i : ι) => if P i ∧ ε i = 1 then 1 else v i) := by
        refine IsDiscreteCubeMorphism.of_forall fun i => ?_
        by_cases h : P i ∧ ε i = 1
        · exact Or.inl ⟨1, fun v => by simp [h]⟩
        · exact Or.inr ⟨i, fun x => x, fun v => by simp [h]⟩
      have h := comp_mem_cubeOn
        (hG (fun i => if P i then 0 else ε i) (fun i hi => by simp [hi])) hφ
      convert h using 1
      funext v
      simp only [Function.comp_apply]
      congr 1
      funext i
      by_cases hP : P i <;> rcases fin_two_cases (ε i) with h | h <;>
        rcases fin_two_cases (v i) with h' | h' <;> simp [hP, h, h'])
  convert key using 1
  funext v
  congr 1
  funext i
  by_cases hP : P i <;> rcases fin_two_cases (v i) with h | h <;> simp [hP, h]

end Nilspace

end B0058
