module

public import B0186.Statements.Main
public import B0174.Abelian.Presentation

public section

namespace B0186

open Statements

universe u

open B0174 B0174.Statements
open B0186.Statements

variable {F : Type*} [Field F] {n m : ℕ} {S : Type}

noncomputable def restrictionError (A : UnitMat F n) (B : UnitMat F m) : Mat F m :=
  pad m A.val - B.val * pad m (1 : Mat F n)

theorem restriction_mul (hn : n ≤ m) (A C : UnitMat F n) (B D : UnitMat F m) :
    (restrictionError (A * C) (B * D)).rank ≤
      (restrictionError A B).rank + (restrictionError C D).rank := by
  have e : restrictionError (A * C) (B * D) =
      restrictionError A B * pad m C.val + B.val * restrictionError C D := by
    unfold restrictionError
    rw [Units.val_mul, Units.val_mul, pad_mul hn, sub_mul, mul_sub,
      mul_assoc B.val (pad m (1 : Mat F n)),
      ← pad_mul hn (1 : Mat F n) C.val, one_mul, mul_assoc B.val]
    abel
  rw [e]
  exact (rank_add_le_add _ _).trans
    (Nat.add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))

theorem restriction_letter (hn : n ≤ m) (A : UnitMat F n) (B : UnitMat F m) (b : Bool) :
    (restrictionError (cond b A A⁻¹) (cond b B B⁻¹)).rank ≤ (pad m A.val - B.val).rank := by
  cases b
  · change (restrictionError A⁻¹ B⁻¹).rank ≤ _
    have e : B.val * restrictionError A⁻¹ B⁻¹ = (B.val - pad m A.val) * pad m (A⁻¹).val := by
      unfold restrictionError
      rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul, sub_mul, ← pad_mul hn, Units.mul_inv]
    rw [← rank_unit_mul B, e, rank_sub_comm B.val (pad m A.val)]
    exact Matrix.rank_mul_le_left _ _
  · change (restrictionError A B).rank ≤ _
    have e : restrictionError A B = (pad m A.val - B.val) * pad m (1 : Mat F n) := by
      rw [restrictionError, sub_mul, ← pad_mul hn, mul_one]
    rw [e]
    exact Matrix.rank_mul_le_left _ _

theorem word_le_of_le (hn : n ≤ m) (A : S → UnitMat F n) (B : S → UnitMat F m)
    (ρ : ℕ) (h : ∀ s, dist (A s).val (B s).val ≤ ρ) (l : List (S × Bool)) :
    dist (FreeGroup.lift A (FreeGroup.mk l)).val (FreeGroup.lift B (FreeGroup.mk l)).val ≤
      l.length * ρ + (max n m - min n m) := by
  have hd (X : Mat F n) (Y : Mat F m) :
      dist X Y = (pad m X - Y).rank := by
    unfold B0186.Statements.dist padDist
    rw [max_eq_right hn, pad_self]
  simp only [hd, max_eq_right hn] at h ⊢
  have aux (w : List (S × Bool)) :
      (restrictionError (FreeGroup.lift A (FreeGroup.mk w))
        (FreeGroup.lift B (FreeGroup.mk w))).rank ≤ w.length * ρ := by
    simp only [FreeGroup.lift_mk]
    induction w with
    | nil => simp [restrictionError]
    | cons x w ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
      rw [add_comm (w.length * ρ)]
      exact (restriction_mul hn _ _ _ _).trans
        (Nat.add_le_add ((restriction_letter hn _ _ x.2).trans (h x.1)) ih)
  have last (X : UnitMat F n) (Y : UnitMat F m) :
      (pad m X.val - Y.val).rank ≤ (restrictionError X Y).rank + (m - min n m) := by
    have e : pad m X.val - Y.val = restrictionError X Y +
        Y.val * (pad m (1 : Mat F n) - 1) := by
      rw [restrictionError, mul_sub, mul_one]
      abel
    rw [e]
    refine (rank_add_le_add _ _).trans (Nat.add_le_add le_rfl ?_)
    rw [rank_unit_mul]
    simpa only [pad_self, max_eq_right hn] using rank_pad_one_sub_pad_one (F := F) m n m
  exact (last _ _).trans (Nat.add_le_add (aux l) le_rfl)

theorem dist_symm (A : Mat F n) (B : Mat F m) : dist A B = dist B A := by
  unfold B0186.Statements.dist padDist
  rw [max_comm, rank_sub_comm]

theorem word_le (A : S → UnitMat F n) (B : S → UnitMat F m)
    (ρ : ℕ) (h : ∀ s, dist (A s).val (B s).val ≤ ρ) (l : List (S × Bool)) :
    dist (FreeGroup.lift A (FreeGroup.mk l)).val (FreeGroup.lift B (FreeGroup.mk l)).val ≤
      l.length * ρ + (max n m - min n m) := by
  rcases le_total n m with hn | hm
  · exact word_le_of_le hn A B ρ h l
  · rw [dist_symm, max_comm, min_comm]
    exact word_le_of_le hm B A ρ (fun s => (dist_symm _ _).trans_le (h s)) l

theorem dist_triangle (A B : Mat F n) (C : Mat F m) :
    dist A C ≤ (A - B).rank + dist B C := by
  unfold B0186.Statements.dist padDist
  have h := rank_add_le_add (pad (max n m) A - pad (max n m) B)
    (pad (max n m) B - pad (max n m) C)
  rwa [sub_add_sub_cancel, ← pad_sub, rank_pad (le_max_left n m)] at h

end B0186
