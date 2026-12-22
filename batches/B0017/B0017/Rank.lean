module

public import B0017.Statements.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0017
open B0017.Statements
open Module Submodule
noncomputable section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def cond (A B C : Submodule K V) :=
  dim (A ⊔ C) + dim (B ⊔ C) - dim (A ⊔ B ⊔ C) - dim C

theorem mono {X Y : Submodule K V} (h : X ≤ Y) : dim X ≤ dim Y := by
  unfold dim
  exact_mod_cast finrank_mono h

variable (X Y Z U W : Submodule K V)

theorem dim_sup_add_dim_inf : dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y := by
  unfold dim
  exact_mod_cast finrank_sup_add_finrank_inf_eq X Y

theorem mutualDim_eq : mutualDim X Y = dim (X ⊓ Y) := by
  unfold mutualDim
  linarith only [dim_sup_add_dim_inf X Y]

theorem condDim_eq : condDim X Y = dim X - dim (X ⊓ Y) := by
  unfold condDim
  linarith only [dim_sup_add_dim_inf X Y]

theorem condDim_nonneg : 0 ≤ condDim X Y := sub_nonneg.mpr (mono le_sup_right)
theorem mutualDim_nonneg : 0 ≤ mutualDim X Y := by rw [mutualDim_eq]; exact Nat.cast_nonneg _

theorem cond_eq : cond X Y Z = condDim ((Y ⊔ Z) ⊓ (X ⊔ Z)) Z := by
  have inside : Z ≤ (Y ⊔ Z) ⊓ (X ⊔ Z) := le_inf le_sup_right le_sup_right
  have id : (Y ⊔ Z) ⊔ (X ⊔ Z) = X ⊔ Y ⊔ Z := by rw [sup_sup_sup_comm, sup_idem, sup_comm Y X]
  unfold cond condDim
  rw [sup_eq_left.mpr inside, ← id]
  linarith only [dim_sup_add_dim_inf (Y ⊔ Z) (X ⊔ Z)]

theorem left {X Y : Submodule K V} (h : X ≤ Y) : condDim X Z ≤ condDim Y Z :=
  sub_le_sub_right (mono (sup_le_sup_right h Z)) (dim Z)

theorem right {Y Z : Submodule K V} (h : Y ≤ Z) : condDim X Z ≤ condDim X Y := by
  rw [condDim_eq, condDim_eq]
  exact sub_le_sub_left (mono (inf_le_inf_left X h)) _

theorem triangle : condDim X Z ≤ condDim X Y + condDim Y Z := by
  have h := right X (show Y ≤ Y ⊔ Z from le_sup_left)
  have he := left Z (show X ≤ X ⊔ Y from le_sup_left)
  unfold condDim at *
  rw [sup_assoc] at he
  linarith only [h, he]

theorem triangleSlack_nonneg : 0 ≤ triangleSlack X Y Z := sub_nonneg.mpr (triangle X Y Z)

theorem join_bound : condDim (X ⊔ Y) Z ≤ condDim X Z + condDim Y Z := by
  have h := right X (show Z ≤ Y ⊔ Z from le_sup_right)
  unfold condDim at *
  rw [sup_assoc]
  linarith only [h]

theorem meet_bound : condDim X (Y ⊓ Z) ≤ condDim X Y + condDim X Z := by
  have h := left Z (show X ⊓ Y ≤ X from inf_le_left)
  simp only [condDim_eq, inf_assoc] at *
  linarith only [h]

theorem join_move : condDim (X ⊔ Y) (U ⊔ W) ≤ condDim X U + condDim Y W :=
  (join_bound _ _ _).trans (add_le_add (right _ le_sup_left) (right _ le_sup_right))

theorem meet_move : condDim (X ⊓ Z) (Y ⊓ Z) ≤ condDim X Y := by
  rw [condDim_eq, show X ⊓ Z ⊓ (Y ⊓ Z) = X ⊓ Z ⊓ Y by
    rw [← inf_assoc, inf_right_comm X Z Y, inf_assoc, inf_assoc, inf_idem, ← inf_assoc]]
  rw [← condDim_eq]
  exact left _ inf_le_left

omit [FiniteDimensional K V] in
theorem condDim_self : condDim X X = 0 := by simp [condDim]

theorem condDim_inf_inf_le : condDim X (X ⊓ Y ⊓ Z) ≤ condDim X Y + condDim X Z := by
  apply (meet_bound _ _ _).trans
  simp only [condDim_eq, ← inf_assoc, inf_idem]
  exact le_rfl

theorem condDim_inf_self : condDim X (X ⊓ Z) = condDim X Z := by
  simp only [condDim_eq, ← inf_assoc, inf_idem]

theorem splitSlack_nonneg : 0 ≤ splitSlack X U W := by
  have h := mono (show X ⊓ U ⊔ X ⊓ W ≤ X from sup_le inf_le_left inf_le_left)
  have e := mono (show (X ⊓ U) ⊓ (X ⊓ W) ≤ U ⊓ W from
    inf_le_inf inf_le_right inf_le_right)
  rw [splitSlack, condDim_eq, condDim_eq, mutualDim_eq]
  linarith only [h, e, dim_sup_add_dim_inf (X ⊓ U) (X ⊓ W)]

end
end B0017
