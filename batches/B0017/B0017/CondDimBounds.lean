module

public import B0017.Inclusion
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017
open B0017.Statements
open Submodule
noncomputable section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable (A B C D E F G X : Submodule K V)

variable [FiniteDimensional K V]

theorem condDim_sides_le :
    condDim (D ⊔ E ⊔ F) (sides A B C D E F G) ≤
      condDim D (A ⊔ B) + condDim D (G ⊔ C) + (condDim E (A ⊔ C) + condDim E (G ⊔ B)) +
      (condDim F (B ⊔ C) + condDim F (G ⊔ A)) := by
  exact (join_move _ _ _ _).trans (add_le_add ((join_move _ _ _ _).trans
    (add_le_add (condDim_inf_inf_le _ _ _) (condDim_inf_inf_le _ _ _))) (condDim_inf_inf_le _ _ _))

theorem condDim_core_le :
    condDim G (core A B C D E F G) ≤
      condDim G (D ⊔ C) + condDim D (A ⊔ B) + (condDim G (E ⊔ B) + condDim E (A ⊔ C)) +
      (condDim G (F ⊔ A) + condDim F (B ⊔ C)) := by
  have step (P U Z : Submodule K V) :
      condDim G (P ⊓ U ⊔ Z) ≤ condDim G (P ⊔ Z) + condDim P U := by
    apply (triangle G (P ⊔ Z) _).trans
    apply add_le_add le_rfl
    apply (join_move _ _ _ _).trans
    rw [condDim_inf_self, condDim_self, add_zero]
  rw [core]
  apply (meet_bound _ _ _).trans
  exact add_le_add ((condDim_inf_inf_le _ _ _).trans (add_le_add (step _ _ _) (step _ _ _)))
    (step _ _ _)

theorem condDim_even_le (two : (2 : K) = 0) :
    condDim ((D ⊔ E ⊔ F) ⊓ (A ⊔ B)) (G ⊔ C) ≤
      condDim D (A ⊔ B) + condDim D (G ⊔ C) + (condDim E (A ⊔ C) + condDim E (G ⊔ B)) +
      (condDim F (B ⊔ C) + condDim F (G ⊔ A)) + (mutualDim G (A ⊔ B) + cond A B C) := by
  let T := (B ⊔ C) ⊓ (A ⊔ C)
  let W := (B ⊔ C) ⊓ ((A ⊔ C) ⊔ (G ⊓ (A ⊔ B)))
  have diff : condDim W T ≤ mutualDim G (A ⊔ B) := by
    unfold W T
    rw [inf_comm (B ⊔ C), inf_comm (B ⊔ C), mutualDim_eq]
    apply (meet_move _ _ _).trans
    rw [sup_comm (A ⊔ C), condDim, sup_assoc, sup_idem, ← condDim]
    rw [condDim_eq]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hW : condDim (W ⊔ (G ⊔ C)) (G ⊔ C) ≤ mutualDim G (A ⊔ B) + cond A B C := by
    have le := right W (show C ≤ G ⊔ C from le_sup_right)
    have htri := triangle W T C
    rw [cond_eq]
    rw [condDim, sup_assoc, sup_idem, ← condDim]
    exact le.trans (htri.trans (add_le_add diff le_rfl))
  apply (triangle _ (sides A B C D E F G ⊓ (A ⊔ B)) _).trans
  exact add_le_add ((meet_move _ _ _).trans (condDim_sides_le A B C D E F G))
    ((left _ (even_inclusion A B C D E F G two)).trans hW)

theorem condDim_odd_le (two : (2 : K) ≠ 0) :
    condDim G (D ⊔ E ⊔ F) ≤
      condDim G (D ⊔ C) + condDim D (A ⊔ B) + (condDim G (E ⊔ B) + condDim E (A ⊔ C)) +
      (condDim G (F ⊔ A) + condDim F (B ⊔ C)) + (mutualDim (A ⊔ B) C + cond A B C) := by
  let T := (B ⊔ C) ⊓ (A ⊔ C)
  have bound : dim ((A ⊔ B) ⊓ T) ≤ mutualDim (A ⊔ B) C + cond A B C := by
    have le := left C (show (A ⊔ B) ⊓ T ≤ T from inf_le_right)
    rw [mutualDim_eq, cond_eq]
    rw [condDim_eq] at le
    have small := mono (show (A ⊔ B) ⊓ T ⊓ C ≤ (A ⊔ B) ⊓ C from inf_le_inf inf_le_left le_rfl)
    change _ ≤ _ + condDim T C
    linarith only [le, small]
  apply (triangle _ (core A B C D E F G) _).trans
  apply add_le_add (condDim_core_le A B C D E F G)
  apply (left _ (odd_inclusion A B C D E F G two)).trans
  rw [sup_comm (D ⊔ E ⊔ F), condDim, sup_assoc, sup_idem, ← condDim]
  rw [condDim_eq]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans bound

end
end B0017
