module

public import B0187.Groups.Diagonal

@[expose] public section

namespace B0187

noncomputable section

open Matrix Statements
open scoped Kronecker

variable {k : Type*} [Field k] {m : ℕ}

abbrev SquareMatrix (k : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) k

def fiveDiagonal (X : SquareMatrix k m) (i : Fin 5) : SquareMatrix k m :=
  if i = 0 then X else 1

def diagonalBlock (X : SquareMatrix k m) : SquareMatrix k (5 * m) :=
  (blockDiagonal (fiveDiagonal X)).submatrix
    ((Equiv.prodComm _ _).trans finProdFinEquiv).symm
    ((Equiv.prodComm _ _).trans finProdFinEquiv).symm

def tensorIndex (m : ℕ) :
    (Fin m × Fin m) × Fin (5 * 5) ≃ Fin (5 * m) × Fin (5 * m) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    ((Equiv.prodComm _ _).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)))

theorem diagonalBlock_transpose (X : SquareMatrix k m) :
    (diagonalBlock X)ᵀ = diagonalBlock Xᵀ := by
  unfold diagonalBlock
  rw [transpose_submatrix, blockDiagonal_transpose]
  congr 2
  funext j
  by_cases h : j = 0 <;> simp [fiveDiagonal, h]

theorem diagonalBlock_tensor (X Y : SquareMatrix k m) :
    (diagonalBlock X ⊗ₖ diagonalBlock Y).submatrix (tensorIndex m) (tensorIndex m) =
      blockDiagonal fun t : Fin (5 * 5) =>
        fiveDiagonal X (finProdFinEquiv.symm t).1 ⊗ₖ fiveDiagonal Y (finProdFinEquiv.symm t).2 := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := (finProdFinEquiv (m := 5) (n := 5)).surjective i
  obtain ⟨⟨u, v⟩, rfl⟩ := (finProdFinEquiv (m := 5) (n := 5)).surjective j
  simp [diagonalBlock, tensorIndex, blockDiagonal_apply, kroneckerMap_apply,
    -finProdFinEquiv_symm_apply, finProdFinEquiv.injective.eq_iff]
  split_ifs <;> simp_all

theorem rank_tensor_sub_diagonalBlock (X Y U V : SquareMatrix k m) :
    ((diagonalBlock X ⊗ₖ diagonalBlock Y - diagonalBlock U ⊗ₖ diagonalBlock V).rank : ℝ) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        ((fiveDiagonal X i ⊗ₖ fiveDiagonal Y j - fiveDiagonal U i ⊗ₖ fiveDiagonal V j).rank :
          ℝ) := by
  let e := tensorIndex m
  rw [← rank_submatrix (diagonalBlock X ⊗ₖ diagonalBlock Y -
    diagonalBlock U ⊗ₖ diagonalBlock V) e e]
  have he (A B : Matrix (Fin (5 * m) × Fin (5 * m)) (Fin (5 * m) × Fin (5 * m)) k) :
      (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := rfl
  rw [he, diagonalBlock_tensor, diagonalBlock_tensor, ← blockDiagonal_sub]
  have h := (isSylvesterRank_matrixRank (K := k)).rankOn_blockDiagonal (5 * 5)
    ((fun t : Fin (5 * 5) => fiveDiagonal X (finProdFinEquiv.symm t).1 ⊗ₖ
      fiveDiagonal Y (finProdFinEquiv.symm t).2) - fun t => fiveDiagonal U
        (finProdFinEquiv.symm t).1 ⊗ₖ fiveDiagonal V (finProdFinEquiv.symm t).2)
  simp only [rankOn_matrixRank] at h
  rw [h, ← (finProdFinEquiv (m := 5) (n := 5)).sum_comp, Fintype.sum_prod_type]
  simp only [Pi.sub_apply, Equiv.symm_apply_apply]

end

end B0187
