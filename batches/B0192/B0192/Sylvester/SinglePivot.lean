module

public import B0192.Sylvester.BlockDiagonal
public import Mathlib.Data.Matrix.Basis

public section

namespace B0192

open Matrix

variable {μ κ D R : Type*} [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
  [DivisionRing D] [Ring R]

theorem columnRank_fromBlocks_one (A : Matrix μ κ D) (B : Matrix μ Unit D)
    (C : Matrix Unit κ D) :
    columnRank (fromBlocks A B (-C) 1) = columnRank (A + B * C) + 1 := by
  let L : Matrix (μ ⊕ Unit) (μ ⊕ Unit) D := fromBlocks 1 (-B) 0 1
  let T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) D := fromBlocks 1 0 C 1
  have hl : fromBlocks 1 B 0 1 * L = 1 := by simp [L, fromBlocks_multiply, fromBlocks_one]
  have ht : T * fromBlocks 1 0 (-C) 1 = 1 := by simp [T, fromBlocks_multiply, fromBlocks_one]
  have he : L * fromBlocks A B (-C) 1 * T = fromBlocks (A + B * C) 0 0 1 := by
    simp [L, T, fromBlocks_multiply]
  rw [columnRank_eq_innerRank, ← innerRank_mul_eq_of_mul_eq_one _ _ hl,
    ← innerRank_mul_eq_of_mul_eq_one' _ _ ht, he, ← columnRank_eq_innerRank,
    columnRank_fromBlocks_diagonal, columnRank_one, Fintype.card_unit]

theorem columnRank_single_extension (f : R →+* D) (A : Matrix μ κ R) (a : μ) (b : κ) (z : R) :
    columnRank ((fromBlocks A 0 (single () b (-1)) (1 : Matrix Unit Unit R) +
      single (Sum.inl a) (Sum.inr ()) z).map f) =
      columnRank ((A + single a b z).map f) + 1 := by
  have he : (fromBlocks A 0 (single () b (-1)) (1 : Matrix Unit Unit R) +
      single (Sum.inl a) (Sum.inr ()) z).map f =
      fromBlocks (A.map f) (single a () (f z)) (-(single () b (1 : D))) 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.single_apply]
    all_goals split <;> simp
  have hh : (A + single a b z).map f = A.map f + single a () (f z) * single () b (1 : D) := by
    ext i j
    by_cases h : a = i <;> by_cases k : b = j <;> simp [h, k]
  rw [he, hh, columnRank_fromBlocks_one]

end B0192
