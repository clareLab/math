module

public import B0188.Statements.Auxiliary
public import B0183.ProP.MixedCharacteristicBound
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix Module

universe u v

section Field

variable {K : Type u} [Field K] {ι κ μ ν : Type v}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (A : Matrix ι κ K) (B : Matrix ι ν K) (D : Matrix μ ν K)

theorem rank_add_le_rank_triangular :
    A.rank + D.rank ≤ (fromBlocks A B 0 D).rank := by
  obtain ⟨i, j, ha⟩ := exists_det_submatrix_ne_zero A le_rfl
  obtain ⟨r, t, hd⟩ := exists_det_submatrix_ne_zero D le_rfl
  have he : (fromBlocks A B 0 D).submatrix (Sum.map i r) (Sum.map j t) =
      fromBlocks (A.submatrix i j) (B.submatrix i t) 0 (D.submatrix r t) := by
    ext x y
    cases x <;> cases y <;> rfl
  have hr := rank_submatrix_le (fromBlocks A B 0 D) (Sum.map i r) (Sum.map j t)
  rw [he, rank_of_det_ne_zero (by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero ha hd),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hr
  exact hr

theorem rank_diagonal_blocks :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  refine le_antisymm ?_ (rank_add_le_rank_triangular A 0 D)
  let L := LinearMap.range A.mulVecLin
  let M := LinearMap.range D.mulVecLin
  let f : L × M →ₗ[K] (ι ⊕ μ → K) :=
    { toFun := fun x => Sum.elim x.1.val x.2.val
      map_add' := by intros; ext i; cases i <;> rfl
      map_smul' := by intros; ext i; cases i <;> rfl }
  have h : LinearMap.range (fromBlocks A 0 0 D).mulVecLin ≤ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(A.mulVecLin.rangeRestrict (x ∘ Sum.inl),
      D.mulVecLin.rangeRestrict (x ∘ Sum.inr)), ?_⟩
    rw [mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero]
    rfl
  refine (Submodule.finrank_mono h).trans (f.finrank_range_le.trans ?_)
  rw [Module.finrank_prod]
  exact le_rfl

end Field

noncomputable section

variable {a b c d : ℕ}

def sumProductEquiv (a c : ℕ) (X : Type v) :
    (Fin a × X) ⊕ (Fin c × X) ≃ Fin (a + c) × X :=
  (Equiv.sumProdDistrib (Fin a) (Fin c) X).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl X))

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R]
  (A : Mat (LocalizedGroupAlgebra G R) a b)
  (B : Mat (LocalizedGroupAlgebra G R) a d)
  (D : Mat (LocalizedGroupAlgebra G R) c d)
  (U : OpenNormalSubgroup G)

omit [IsDomain R] in
theorem quotientRank_triangular [Fintype (GroupQuotient U)] :
    quotientRank (triangularMatrix A B D) U =
      (fromBlocks (quotientMatrix A U) (quotientMatrix B U) 0 (quotientMatrix D U)).rank := by
  have he : (quotientMatrix (triangularMatrix A B D) U).submatrix
      (sumProductEquiv a c _) (sumProductEquiv b d _) =
      fromBlocks (quotientMatrix A U) (quotientMatrix B U) 0 (quotientMatrix D U) := by
    ext i j
    rcases i with ⟨i, x⟩ | ⟨i, x⟩ <;> rcases j with ⟨j, y⟩ | ⟨j, y⟩ <;>
      simp [quotientMatrix, triangularMatrix, sumProductEquiv]
  rw [← he, rank_submatrix]
  unfold quotientRank
  congr!

theorem normalizedRank_triangular :
    normalizedRank A U + normalizedRank D U ≤ normalizedRank (triangularMatrix A B D) U := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  rw [← add_div, ← Nat.cast_add, quotientRank_triangular]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (rank_add_le_rank_triangular _ _ _)

theorem normalizedRank_diagonal :
    normalizedRank (triangularMatrix A 0 D) U = normalizedRank A U + normalizedRank D U := by
  let _ := Fintype.ofFinite (GroupQuotient U)
  have he : quotientMatrix (0 : Mat (LocalizedGroupAlgebra G R) a d) U = 0 := by
    ext
    simp [quotientMatrix]
  unfold normalizedRank
  rw [quotientRank_triangular, he, rank_diagonal_blocks, Nat.cast_add, add_div]
  rfl

end

end B0188
