module

public import B0194.Rank.RelationInequalities

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {κ μ ν α : Type}
  [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]
  {ρ : SylvesterRank R}

theorem matrixRank_submatrix (A : Matrix μ κ (End ρ)) (e : ν → μ) (f : α → κ) :
    matrixRank (A.submatrix e f) ≤ matrixRank A := by
  classical
  have he : A.submatrix e f = (1 : Matrix μ μ (End ρ)).submatrix e id * A *
      (1 : Matrix κ κ (End ρ)).submatrix id f := by
    conv_rhs => arg 1; arg 2; rw [← A.submatrix_id_id]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  rw [he]
  exact (matrixRank_mul _ _).1.trans (matrixRank_mul _ _).2

theorem matrixRank_reindex (A : Matrix μ κ (End ρ)) (e : ν ≃ μ) (f : α ≃ κ) :
    matrixRank (A.submatrix e f) = matrixRank A := by
  refine le_antisymm (matrixRank_submatrix _ _ _) ?_
  have h := matrixRank_submatrix (A.submatrix e f) e.symm f.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at h

theorem matrixRank_triangular (A : Matrix μ κ (End ρ)) (C : Matrix μ α (End ρ))
    (B : Matrix ν α (End ρ)) :
    matrixRank A + matrixRank B ≤ matrixRank (fromBlocks A C 0 B) := by
  classical
  let L : Matrix ν (μ ⊕ ν) (End ρ) := fromCols 0 1
  let P : Matrix (κ ⊕ α) κ (End ρ) := fromRows 1 0
  let X := fromBlocks A C 0 B
  have h := matrixRank_mul_add_mul L X P
  have hl : L * X = fromCols 0 B := by simp [L, X, fromCols_mul_fromBlocks]
  have hp : X * P = fromRows A 0 := by simp [X, P, fromBlocks_mul_fromRows]
  have hz : L * (X * P) = 0 := by
    rw [← Matrix.mul_assoc, hl]
    simp [P, fromCols_mul_fromRows]
  rw [hz, matrixRank_zero, add_zero] at h
  have ha : matrixRank A ≤ matrixRank (X * P) := by
    rw [hp]
    exact matrixRank_submatrix (fromRows A (0 : Matrix ν κ (End ρ))) Sum.inl id
  have hb : matrixRank B ≤ matrixRank (L * X) := by
    rw [hl]
    exact matrixRank_submatrix (fromCols (0 : Matrix ν κ (End ρ)) B) id Sum.inr
  rw [add_comm]
  exact (add_le_add hb ha).trans h

theorem matrixRank_diagonal (A : Matrix μ κ (End ρ)) (B : Matrix ν α (End ρ)) :
    matrixRank (fromBlocks A 0 0 B) = matrixRank A + matrixRank B := by
  classical
  let L : Matrix (μ ⊕ ν) μ (End ρ) := fromRows 1 0
  let P : Matrix κ (κ ⊕ α) (End ρ) := fromCols 1 0
  let M : Matrix (μ ⊕ ν) ν (End ρ) := fromRows 0 1
  let Q : Matrix α (κ ⊕ α) (End ρ) := fromCols 0 1
  have he : fromBlocks A 0 0 B = L * A * P + M * B * Q := by
    simp only [L, P, M, Q, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (i | i) (j | j) <;> simp
  refine le_antisymm ?_ (matrixRank_triangular A 0 B)
  rw [he]
  exact (matrixRank_add_le _ _).trans (add_le_add
    ((matrixRank_mul _ _).1.trans (matrixRank_mul _ _).2)
    ((matrixRank_mul _ _).1.trans (matrixRank_mul _ _).2))

end B0194.PP
