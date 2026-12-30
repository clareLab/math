module

public import B0187.Rank.DiagonalTensor
public import B0187.Rank.Conjugation

@[expose] public section

namespace B0187

noncomputable section

open Statements Matrix Filter Topology
open scoped Kronecker

variable {k : Type*} [Field k] {m : ℕ}

theorem rank_tensor_sub_diagonalBlock_eq (X Y U V : SquareMatrix k m) :
    ((diagonalBlock X ⊗ₖ diagonalBlock Y - diagonalBlock U ⊗ₖ diagonalBlock V).rank : ℝ) =
      ((X ⊗ₖ Y - U ⊗ₖ V).rank : ℝ) +
        4 * (m : ℝ) * (((X - U).rank : ℝ) + (Y - V).rank) := by
  have he : X ⊗ₖ (1 : SquareMatrix k m) - U ⊗ₖ (1 : SquareMatrix k m) =
      (X - U) ⊗ₖ (1 : SquareMatrix k m) := by
    ext
    simp [kroneckerMap_apply, sub_mul]
  have he' : (1 : SquareMatrix k m) ⊗ₖ Y - (1 : SquareMatrix k m) ⊗ₖ V =
      (1 : SquareMatrix k m) ⊗ₖ (Y - V) := by
    ext
    simp [kroneckerMap_apply, mul_sub]
  rw [rank_tensor_sub_diagonalBlock, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, fiveDiagonal, he, he', rank_kronecker]
  ring

theorem rank_tensor_sub_diagonalBlock_le (X Y U V : SquareMatrix k m) :
    ((diagonalBlock X ⊗ₖ diagonalBlock Y - diagonalBlock U ⊗ₖ diagonalBlock V).rank : ℝ) ≤
      5 * (m : ℝ) * (((X - U).rank : ℝ) + (Y - V).rank) := by
  rw [rank_tensor_sub_diagonalBlock_eq]
  have h : (X ⊗ₖ Y - U ⊗ₖ V).rank ≤ (X - U).rank * m + m * (Y - V).rank := by
    rw [kronecker_sub_kronecker]
    refine (rank_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using rank_kronecker_le (X - U) Y
    · simpa using rank_kronecker_le' U (Y - V)
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at he
  linarith

end

end B0187
