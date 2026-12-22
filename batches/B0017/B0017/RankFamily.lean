module

public import B0017.RankFamilyBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017.RankFamily
open B0017.Statements
open Finset Submodule
noncomputable section

variable {K V I : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype I]

variable [FiniteDimensional K V]

theorem remove (X C U T : Submodule K V) :
    condDim X ((X ⊓ U ⊓ T) ⊔ C) ≤ splitSlack X U C + condDim X T := by
  let W := (X ⊓ U ⊓ T) ⊔ C
  have h := even_bound C (X ⊓ U ⊓ T) X X U
  have le : condDim (X ⊓ U) W ≤ condDim X T := by
    apply (right _ (show X ⊓ U ⊓ T ≤ W from le_sup_left)).trans
    rw [condDim_inf_self]
    exact left _ inf_le_left
  rw [condDim_self, add_zero] at h
  exact h.trans (add_le_add le_rfl le)

theorem restore (G Y W J : Submodule K V) (incl : G ⊓ Y ≤ W ⊔ J) :
    condDim G W ≤ condDim G Y + dim J := by
  apply (triangle _ (G ⊓ Y) _).trans
  rw [condDim_inf_self]
  apply add_le_add le_rfl
  apply (left W incl).trans
  rw [sup_comm W, condDim, sup_assoc, sup_idem, ← condDim, condDim_eq]
  exact sub_le_self _ (Nat.cast_nonneg _)

variable (A D : I → Submodule K V) (G X : Submodule K V)

theorem vanishing_bound (a l : I) (ne : a ≠ l)
    (vanish : ((Fintype.card I - 1 : ℕ) : K) = 0) :
    condDim G (X ⊔ A l) ≤
      condDim G (X ⊔ A l ⊔ A a) + splitSlack X (others A l) (A l) + condDim X (iSup D) +
      (∑ i, (mutualDim (A i) (others A i) + mutualDim G (others A i))) +
      ∑ i, (condDim (D i) (others A i) + condDim (D i) (G ⊔ A i)) := by
  let T := iSup (clean A D G)
  let Y := (X ⊓ others A l ⊓ T) ⊔ A l
  have hY : condDim (X ⊔ A l ⊔ A a) (Y ⊔ A a) ≤
      splitSlack X (others A l) (A l) + condDim X T := by
    apply (join_move _ _ _ _).trans
    rw [condDim_self, add_zero]
    apply (join_bound _ _ _).trans
    have le : condDim (A l) Y ≤ 0 := by
      simpa only [condDim_self] using right (A l) (show A l ≤ Y from le_sup_right)
    simpa only [add_zero] using add_le_add (remove X (A l) (others A l) T) le
  have first := (restore G _ _ _ (vanish_inclusion A D G X a l ne vanish)).trans
    (add_le_add (triangle _ (X ⊔ A l ⊔ A a) _) (contribution A G a))
  have second := triangle X (iSup D) T
  have third := condDim_iSup_clean_le A D G
  unfold Y T at *
  linarith only [first, hY, second, third]

theorem rankInequalityFamily_of_any_char (a l : I) (ne : a ≠ l) :
    condDim G (X ⊔ A l) ≤
      condDim G (X ⊔ A l ⊔ A a) + splitSlack X (others A l) (A l) + condDim X (iSup D) +
      triangleSlack G X (iSup D) +
      ∑ i, (mutualDim (A i) (others A i) + mutualDim G (others A i) +
        condDim (D i) (others A i) + condDim (D i) (G ⊔ A i) + condDim G (D i ⊔ A i)) := by
  simp only [sum_add_distrib]
  by_cases zero : ((Fintype.card I - 1 : ℕ) : K) = 0
  · have h := vanishing_bound A D G X a l ne zero
    simp only [sum_add_distrib] at h
    linarith only [h, triangleSlack_nonneg G X (iSup D),
      sum_nonneg (s := univ) (fun i _ => condDim_nonneg G (D i ⊔ A i))]
  · have : Nonempty I := ⟨a⟩
    have h := invertible_bound A D G zero
    rw [sum_add_distrib] at h
    unfold triangleSlack
    linarith only [h, right G (show X ≤ X ⊔ A l from le_sup_left),
      condDim_nonneg G (X ⊔ A l ⊔ A a), splitSlack_nonneg X (others A l) (A l),
      condDim_nonneg X (iSup D),
      sum_nonneg (s := univ) (fun i _ => mutualDim_nonneg G (others A i)),
      sum_nonneg (s := univ) (fun i _ => condDim_nonneg (D i) (G ⊔ A i))]

end
end B0017.RankFamily
