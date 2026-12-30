module

public import B0194.Rank.RowRelations

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix Module

variable {G D ι κ μ α ν : Type*} [Group G] [DivisionRing D]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype ν]
  (φ : MonoidAlgebra ℂ G →+* D)
  (he : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A = rowRank (A.map φ))
  (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
  (C : Matrix α κ (MonoidAlgebra ℂ G)) (F : Matrix α ν (MonoidAlgebra ℂ G))

include he in
theorem vnRank_eq_rowRank_map : vnRank A = rowRank (A.map φ) := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  rw [← vnRank_submatrix_equiv A e f, he, ← Matrix.submatrix_map, rowRank_submatrix_equiv]

include he in
theorem dim_projectedKernel_add_finrank :
    dim (projectedKernel A B) + finrank D (rowRelations (A.map φ) (B.map φ)) =
      Fintype.card κ := by
  have hh := finrank_rowRelations (A.map φ) (B.map φ)
  rw [dim_projectedKernel, SylvesterRank.ppLength, rankOf_vnRankSylvester,
    rankOf_vnRankSylvester, vnRank_eq_rowRank_map φ he, vnRank_eq_rowRank_map φ he,
    fromCols_map, ← hh, Nat.cast_add]
  ring

include he in
theorem projectedKernel_eq_iff_rowRelations :
    projectedKernel A B = projectedKernel C F ↔
      rowRelations (A.map φ) (B.map φ) = rowRelations (C.map φ) (F.map φ) := by
  have h := dim_projectedKernel_add_finrank φ he (fromRows A C) (fromBlocks B 0 0 F)
  rw [← projectedKernel_inf, fromRows_map, fromBlocks_map, Matrix.map_zero _ (map_zero φ),
    Matrix.map_zero _ (map_zero φ), rowRelations_stacked] at h
  have h₁ := dim_projectedKernel_add_finrank φ he A B
  have h₂ := dim_projectedKernel_add_finrank φ he C F
  let X := rowRelations (A.map φ) (B.map φ)
  let Y := rowRelations (C.map φ) (F.map φ)
  constructor
  · intro hx
    rw [hx, inf_idem] at h
    rw [hx] at h₁
    have hu : X = X ⊔ Y := Submodule.eq_of_le_of_finrank_le le_sup_left
      (Nat.cast_le (α := ℝ) |>.mp <| by unfold X Y; linarith)
    have hv : Y = X ⊔ Y := Submodule.eq_of_le_of_finrank_le le_sup_right
      (Nat.cast_le (α := ℝ) |>.mp <| by unfold X Y; linarith)
    exact hu.trans hv.symm
  · intro hy
    rw [hy, sup_idem] at h
    rw [hy] at h₁
    have hu : projectedKernel A B ⊓ projectedKernel C F = projectedKernel A B :=
      eq_of_le_of_dim_le _ _ inf_le_left (by linarith)
    have hv : projectedKernel A B ⊓ projectedKernel C F = projectedKernel C F :=
      eq_of_le_of_dim_le _ _ inf_le_right (by linarith)
    exact hu.symm.trans hv

end B0194
