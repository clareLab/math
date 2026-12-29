module

public import B0177.Criteria
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

theorem submatrix_eq_mul_mul {m n p q : ℕ} (A : RM R m n) (f : Fin p → Fin m)
    (g : Fin q → Fin n) :
    A.submatrix f g = (1 : RM R m m).submatrix f id * A * (1 : RM R n n).submatrix id g := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem directSum_one (m s : ℕ) : directSum (1 : RM R m m) (1 : RM R s s) = 1 := by
  rw [directSum, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

namespace SylvesterRank

variable (r : SylvesterRank R)

theorem rank_submatrix_le {m n p q : ℕ} (A : RM R m n) (f : Fin p → Fin m)
    (g : Fin q → Fin n) : r.rank (A.submatrix f g) ≤ r.rank A := by
  rw [submatrix_eq_mul_mul]
  exact (r.rank_mul_le_left _ _).trans (r.rank_mul_le_right _ _)

theorem rank_submatrix_equiv {m n p q : ℕ} (A : RM R m n) (f : Fin p ≃ Fin m)
    (g : Fin q ≃ Fin n) : r.rank (A.submatrix f g) = r.rank A := by
  refine le_antisymm (r.rank_submatrix_le A f g) ?_
  have h := r.rank_submatrix_le (A.submatrix f g) f.symm g.symm
  simpa [Matrix.submatrix_submatrix] using h

theorem rank_one_eq (n : ℕ) : r.rank (1 : RM R n n) = n := by
  induction n with
  | zero =>
    have h : (1 : RM R 0 0) = 0 := Matrix.ext fun i _ => i.elim0
    rw [h, r.rank_zero]
    simp
  | succ n ih =>
    rw [← directSum_one n 1, r.rank_directSum, ih, r.rank_one]
    push_cast
    ring

theorem rank_le_cols {m n : ℕ} (A : RM R m n) : r.rank A ≤ n := by
  simpa [r.rank_one_eq] using r.rank_mul_le_right A (1 : RM R n n)

theorem rank_le_rows {m n : ℕ} (A : RM R m n) : r.rank A ≤ m := by
  simpa [r.rank_one_eq] using r.rank_mul_le_left (1 : RM R m m) A

theorem rankCondition (r : SylvesterRank R) : RankCondition R := by
  rw [rankCondition_iff_matrix]
  intro n m f g hgf
  have h := (r.rank_mul_le_left g f).trans (r.rank_le_cols g)
  rw [hgf, r.rank_one_eq] at h
  exact_mod_cast h

end SylvesterRank

end B0177
