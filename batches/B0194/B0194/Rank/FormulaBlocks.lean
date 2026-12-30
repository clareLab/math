module

public import B0194.Rank.FormulaOperations

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R S : Type u} [Ring R] [Ring S] {κ μ ν α : Type}
  [Fintype κ] [Fintype α]
  {M : TestModule S} (A : Matrix μ κ R) (C : Matrix μ α R) (B : Matrix ν α R)
  {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)

theorem act_blocks_left (x : Tuple M κ) :
    act ((fromBlocks A C 0 B).map f) (Sum.elim x (0 : Tuple M α)) =
      Sum.elim (act (A.map f) x) 0 := by
  funext i
  cases i <;> simp [act, Fintype.sum_sum_type]

theorem act_blocks_right (x : Tuple M (κ ⊕ α)) :
    act ((fromBlocks A C 0 B).map f) x ∘ Sum.inr = act (B.map f) (x ∘ Sum.inr) := by
  funext i
  simp [act, Fintype.sum_sum_type]

theorem act_diagonal_left (x : Tuple M (κ ⊕ α)) :
    act ((fromBlocks A 0 0 B).map f) x ∘ Sum.inl = act (A.map f) (x ∘ Sum.inl) := by
  funext i
  simp [act, Fintype.sum_sum_type]

theorem act_diagonal_zero (x : Tuple M (κ ⊕ α)) (hl : act (A.map f) (x ∘ Sum.inl) = 0)
    (hr : act (B.map f) (x ∘ Sum.inr) = 0) : act ((fromBlocks A 0 0 B).map f) x = 0 := by
  rw [← act_diagonal_left A B f x] at hl
  rw [← act_blocks_right A 0 B f x] at hr
  funext i
  cases i with
  | inl i => exact congrFun hl i
  | inr i => exact congrFun hr i

def sectionLeft (P : Formula R (κ ⊕ α)) : Formula R κ := fun M x => P M (Sum.elim x 0)

def projectRight (P : Formula R (κ ⊕ α)) : Formula R α :=
  fun M y => ∃ x, P M (Sum.elim x y)

theorem split_right (ρ : SylvesterRank R) {P : Formula R (κ ⊕ α)} (hp : Definable P) :
    Definable (sectionLeft P) ∧ Definable (projectRight P) ∧
      length ρ P = length ρ (sectionLeft P) + length ρ (projectRight P) := by
  let T : Relation R κ α := fun M x y => P M (Sum.elim x y)
  have he : graph T = P := by
    funext M x
    exact congrArg (P M) (funext fun i => by cases i <;> rfl)
  have ht : Definable (graph T) := he.symm ▸ hp
  obtain ⟨hi, hk, h⟩ := split_image ρ ht
  rw [he, add_comm] at h
  exact ⟨hk, hi, h⟩

end B0194.PP
