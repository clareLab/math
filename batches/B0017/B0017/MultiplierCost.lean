module

public import B0017.InvertibleMultiplier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.Multiplier
open B0017.Statements
open Finset Submodule
noncomputable section

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype I]

variable [FiniteDimensional K V]
variable (A D : I → Submodule K V) (G X : Submodule K V)

theorem join_cost : condDim (iSup A) (iSup D) ≤ ∑ i, condDim (A i) (D i) := by
  classical
  rw [← sup_univ_eq_iSup, ← sup_univ_eq_iSup]
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [condDim_self]
  | @insert i s hi ih =>
    rw [sup_insert, sup_insert, sum_insert hi]
    exact (join_move _ _ _ _).trans (add_le_add le_rfl ih)

theorem meet_cost : condDim G (iInf A) ≤ ∑ i, condDim G (A i) := by
  classical
  rw [← inf_univ_eq_iInf]
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [condDim]
  | @insert i s hi ih =>
    rw [inf_insert, sum_insert hi]
    exact (meet_bound _ _ _).trans (add_le_add le_rfl ih)

theorem join_dim : dim (iSup A) ≤ ∑ i, dim (A i) := by
  have h := join_cost A (fun _ => ⊥)
  have id : (⨆ _ : I, (⊥ : Submodule K V)) = ⊥ :=
    le_antisymm (iSup_le fun _ => le_rfl) bot_le
  have zero : dim (⊥ : Submodule K V) = 0 := by simp [dim]
  simpa only [id, condDim, sup_bot_eq, zero, sub_zero] using h

theorem clean_cost : condDim (iSup D) (iSup (clean A D G)) ≤
    ∑ i, (condDim (D i) (others A i) + condDim (D i) (G ⊔ A i)) :=
  (join_cost _ _).trans (sum_le_sum fun i _ => trim (D i) (others A i) (G ⊔ A i))

theorem fitted_cost : condDim G (iInf (fitted A D)) ≤
    ∑ i, (condDim (D i) (others A i) + condDim G (D i ⊔ A i)) := by
  apply (meet_cost _ _).trans
  refine sum_le_sum fun i _ => ?_
  apply (triangle _ (D i ⊔ A i) _).trans
  rw [add_comm]
  apply add_le_add _ le_rfl
  apply (join_move _ _ _ _).trans
  rw [stay, condDim_self, add_zero]

theorem contribution (a : I) :
    dim (A a ⊓ (others A a ⊔ (⨆ i, G ⊓ others A i))) ≤
      ∑ i, (mutualDim (A i) (others A i) + mutualDim G (others A i)) := by
  let T := ⨆ i, G ⊓ others A i
  have bound : dim T ≤ ∑ i, mutualDim G (others A i) := by
    simp only [mutualDim_eq]
    exact join_dim _
  have small := single_le_sum (s := univ) (f := fun i => mutualDim (A i) (others A i))
    (fun _ _ => mutualDim_nn _ _) (mem_univ a)
  have both := mono (show A a ⊔ others A a ≤ A a ⊔ (others A a ⊔ T) from
    sup_le_sup le_rfl le_sup_left)
  have nnT := mutualDim_nn (others A a) T
  rw [sum_add_distrib, ← mutualDim_eq]
  change mutualDim (A a) (others A a ⊔ T) ≤ _
  apply le_trans _ (add_le_add small bound)
  unfold mutualDim at *
  linarith only [both, nnT]

theorem invert_cost [Nonempty I] (unit : ((Fintype.card I - 1 : ℕ) : K) ≠ 0) :
    condDim G (iSup D) ≤ (∑ i, mutualDim (A i) (others A i)) +
      ∑ i, (condDim (D i) (others A i) + condDim G (D i ⊔ A i)) := by
  let J := ⨆ i, A i ⊓ others A i
  have bound : dim J ≤ ∑ i, mutualDim (A i) (others A i) := by
    simp only [mutualDim_eq]
    exact join_dim _
  apply (triangle _ (G ⊓ iInf (fitted A D)) _).trans
  rw [stay, add_comm]
  apply add_le_add _ (fitted_cost A D G)
  apply (left _ (invert_inclusion A D G unit)).trans
  rw [sup_comm (iSup D), condDim, sup_assoc, sup_idem, ← condDim, condDim_eq]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans bound

end
end B0017.Multiplier
