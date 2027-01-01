module

public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R : Type*} [Ring R] (ρ : SylvesterRank R)
  {ι κ μ ν α β : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype α] [Fintype β]

def ppLength (A : Matrix ι κ R) (B : Matrix ι μ R) : ℝ :=
  Fintype.card κ - ρ.rankOf (fromCols A B) + ρ.rankOf B

theorem rankOf_fromCols_comm (A : Matrix ι κ R) (B : Matrix ι μ R) :
    ρ.rankOf (fromCols A B) = ρ.rankOf (fromCols B A) := by
  have he : fromCols A B = (fromCols B A).submatrix (Equiv.refl ι) (Equiv.sumComm κ μ) := by
    ext i (j | j) <;> rfl
  rw [he, ρ.rankOf_submatrix_equiv]

theorem rankOf_fromCols_assoc (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix ι ν R) :
    ρ.rankOf (fromCols (fromCols A B) C) = ρ.rankOf (fromCols A (fromCols B C)) := by
  have he : fromCols (fromCols A B) C =
      (fromCols A (fromCols B C)).submatrix (Equiv.refl ι) (Equiv.sumAssoc κ μ ν) := by
    ext i ((j | j) | j) <;> rfl
  rw [he, ρ.rankOf_submatrix_equiv]

theorem ppLength_split (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix ι ν R) :
    ρ.ppLength (fromCols A B) C = ρ.ppLength A (fromCols B C) + ρ.ppLength B C := by
  unfold ppLength
  rw [ρ.rankOf_fromCols_assoc, Fintype.card_sum, Nat.cast_add]
  ring

theorem ppLength_le_card (A : Matrix ι κ R) (B : Matrix ι μ R) :
    ρ.ppLength A B ≤ Fintype.card κ := by
  classical
  have h := ρ.rankOf_mul_le_left (fromCols A B)
    (fromRows (0 : Matrix κ μ R) (1 : Matrix μ μ R))
  rw [fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add] at h
  unfold ppLength
  linarith

theorem ppLength_nonneg (A : Matrix ι κ R) (B : Matrix ι μ R) :
    0 ≤ ρ.ppLength A B := by
  classical
  have h := ρ.rankOf_mul_le_right (fromCols A (1 : Matrix ι ι R))
    (fromBlocks (1 : Matrix κ κ R) 0 0 B)
  rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero,
    Matrix.one_mul, add_zero, zero_add, ρ.rankOf_fromBlocks_diagonal, ρ.rankOf_one] at h
  unfold ppLength
  linarith

theorem ppLength_le_of_factorization (A : Matrix ι κ R) (B : Matrix ι μ R)
    (A' : Matrix α κ R) (B' : Matrix α β R) (C : Matrix β (κ ⊕ μ) R) (D : Matrix α ι R)
    (h : fromCols A' (0 : Matrix α μ R) = D * fromCols A B + B' * C) :
    ρ.ppLength A B ≤ ρ.ppLength A' B' := by
  classical
  let M := fromBlocks (fromCols A B) 0 (fromCols A' (0 : Matrix α μ R)) B'
  have hu : ρ.rankOf M ≤ ρ.rankOf (fromCols A B) + ρ.rankOf B' := by
    let L := fromBlocks (1 : Matrix ι ι R) 0 D (1 : Matrix α α R)
    let T := fromBlocks (1 : Matrix (κ ⊕ μ) (κ ⊕ μ) R) 0 C (1 : Matrix β β R)
    let J := fromBlocks (fromCols A B) 0 0 B'
    have hm : M = L * J * T := by
      unfold M L J T
      rw [h, fromBlocks_multiply, fromBlocks_multiply]
      simp
    rw [hm, ← ρ.rankOf_fromBlocks_diagonal]
    exact (ρ.rankOf_mul_le_left _ _).trans (ρ.rankOf_mul_le_right _ _)
  let e := (Equiv.sumAssoc μ κ β).symm.trans
    (Equiv.sumCongr (Equiv.sumComm μ κ) (Equiv.refl β))
  have he : fromBlocks B (fromCols A (0 : Matrix ι β R)) 0 (fromCols A' B') =
      M.submatrix (Equiv.refl _) e := by
    ext (i | i) (j | (j | j)) <;> rfl
  have hl := ρ.rankOf_le_fromBlocks B (fromCols A (0 : Matrix ι β R)) (fromCols A' B')
  rw [he, ρ.rankOf_submatrix_equiv] at hl
  unfold ppLength
  linarith

end B0194.SylvesterRank
