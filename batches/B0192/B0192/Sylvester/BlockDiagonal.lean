module

public import B0192.Sylvester.RowPartition

public section

namespace B0192

open Matrix

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  {D : Type*} [DivisionRing D]

theorem columnRank_fromBlocks_diagonal (A : Matrix ι κ D) (B : Matrix μ ν D) :
    columnRank (fromBlocks A 0 0 B) = columnRank A + columnRank B := by
  rw [columnRank_eq_innerRank, columnRank_eq_innerRank, columnRank_eq_innerRank]
  refine le_antisymm ?_ ((isSylvesterDomain_divisionRing D).add_le_innerRank_fromBlocks A 0 B)
  rw [← fromRows_fromCols_eq_fromBlocks]
  refine (innerRank_fromRows_le _ _).trans (add_le_add (innerRank_fromCols_zero _).le ?_)
  have h := innerRank_fromCols_le (0 : Matrix μ κ D) B
  rwa [innerRank_zero, zero_add] at h

universe u v

theorem exists_matrix_rank_sum {R : Type u} [Ring R]
    (s : Finset (Σ n : ℕ, Matrix (Fin n) (Fin n) R)) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) R), ∀ (E : Type v) [DivisionRing E] (f : R →+* E),
      rightRank (B.map f) = ∑ a ∈ s, rightRank (a.2.map f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun E _ f => ?_⟩
    rw [rightRank_eq_columnRank, Matrix.map_zero _ (map_zero f), columnRank_eq_innerRank,
      innerRank_zero, Finset.sum_empty]
  | @insert a s ha ih =>
    obtain ⟨n, B, hb⟩ := ih
    let e := (Fintype.equivFin (Fin a.1 ⊕ Fin n)).symm
    refine ⟨_, (fromBlocks a.2 0 0 B).submatrix e e, fun E _ f => ?_⟩
    rw [Finset.sum_insert ha, ← hb E f, rightRank_eq_columnRank, rightRank_eq_columnRank,
      rightRank_eq_columnRank, ← submatrix_map, columnRank_submatrix, fromBlocks_map,
      Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f),
      columnRank_fromBlocks_diagonal]

end B0192
