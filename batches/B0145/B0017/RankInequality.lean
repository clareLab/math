module

public import B0017.CondDimBounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017
open B0017.Statements
open Submodule
noncomputable section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable (A B C D E F G X : Submodule K V)

variable [FiniteDimensional K V]

theorem even_bound (S U : Submodule K V) :
    condDim X (G ⊔ C) ≤ splitSlack X U C + condDim X S + condDim (S ⊓ U) (G ⊔ C) := by
  let W := G ⊔ C
  have sm := mono (show X ⊓ C ⊔ (X ⊓ U ⊓ W) ≤ X ⊓ W from sup_le
    (inf_le_inf le_rfl le_sup_right) (inf_le_inf inf_le_left le_rfl))
  have inter := mono (show X ⊓ C ⊓ (X ⊓ U ⊓ W) ≤ U ⊓ C from le_inf
    (inf_le_right.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right))
  have first : condDim X W ≤ splitSlack X U C + condDim (X ⊓ U) W := by
    simp only [splitSlack, condDim_eq, mutualDim_eq]
    linarith only [sm, inter, dim_sup_add_dim_inf (X ⊓ C) (X ⊓ U ⊓ W)]
  have second := triangle (X ⊓ U) (S ⊓ U) W
  change condDim X W ≤ _ + condDim (S ⊓ U) W
  linarith only [first, second, meet_move X S U]

theorem odd_bound (S : Submodule K V) :
    condDim X (G ⊔ C) + mutualDim (A ⊔ B) C ≤ splitSlack X (A ⊔ B) C + triangleSlack G X S +
      condDim G S + mutualDim X A + mutualDim G C + mutualDim B (A ⊔ C) +
      condDim B (G ⊔ (A ⊔ C)) := by
  have upper : dim (X ⊔ (G ⊔ C)) ≤ dim (X ⊔ C) + condDim G X := by
    have le := right G (show X ≤ X ⊔ C from le_sup_left)
    unfold condDim at *
    rw [sup_left_comm G X C] at le
    linarith only [le]
  have first : mutualDim X (A ⊔ B) ≤ mutualDim X A + dim B := by
    have small := mono (show X ⊔ A ≤ X ⊔ (A ⊔ B) from sup_le_sup le_rfl le_sup_left)
    have big := mutualDim_nonneg A B
    unfold mutualDim at *
    linarith only [small, big]
  have second : dim B ≤ mutualDim B (A ⊔ C) + dim G + condDim B (G ⊔ (A ⊔ C)) := by
    have le := mono (show B ⊔ (A ⊔ C) ≤ B ⊔ (G ⊔ (A ⊔ C)) from sup_le_sup le_rfl le_sup_right)
    have c := mutualDim_nonneg G (A ⊔ C)
    unfold mutualDim condDim at *
    linarith only [le, c]
  have nonneg := condDim_nonneg X S
  unfold triangleSlack splitSlack mutualDim condDim at *
  linarith only [upper, first, second, nonneg]

theorem rank_ineqT_nonpos : ineqT dim A B C D E F G X ≤ 0 := by
  let S := D ⊔ E ⊔ F
  change condDim X (G ⊔ C) - (
    splitSlack X (A ⊔ B) C + condDim X S + triangleSlack G X S +
    condDim D (A ⊔ B) + condDim E (A ⊔ C) + condDim F (B ⊔ C) + cond A B C +
    condDim D (G ⊔ C) + condDim E (G ⊔ B) + condDim F (G ⊔ A) + mutualDim G (A ⊔ B) +
    condDim G (D ⊔ C) + condDim G (E ⊔ B) + condDim G (F ⊔ A) +
    mutualDim X A + mutualDim G C + mutualDim B (A ⊔ C) + condDim B (G ⊔ (A ⊔ C))) ≤ 0
  by_cases two : (2 : K) = 0
  · linarith only [even_bound C G X S (A ⊔ B), condDim_even_le A B C D E F G two,
      triangleSlack_nonneg G X S, condDim_nonneg G (D ⊔ C), condDim_nonneg G (E ⊔ B),
      condDim_nonneg G (F ⊔ A), mutualDim_nonneg X A, mutualDim_nonneg G C,
      mutualDim_nonneg B (A ⊔ C), condDim_nonneg B (G ⊔ (A ⊔ C))]
  · linarith only [odd_bound A B C G X S, condDim_odd_le A B C D E F G two, condDim_nonneg X S,
      condDim_nonneg D (G ⊔ C), condDim_nonneg E (G ⊔ B), condDim_nonneg F (G ⊔ A),
      mutualDim_nonneg G (A ⊔ B)]

end
end B0017
