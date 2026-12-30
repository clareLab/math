module

public import B0194.Rank.RelativeRank

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

variable {R ι κ μ ν α β γ δ : Type*} [Ring R]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (p : SylvesterRank R)

theorem relativeRank_diagonal (A : Matrix ι κ R) (B : Matrix μ ν R) (M : Matrix μ κ R)
    (C : Matrix α β R) (D : Matrix γ δ R) (N : Matrix γ β R) :
    p.relativeRank (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) (fromBlocks M 0 0 N) =
      p.relativeRank A B M + p.relativeRank C D N := by
  let Z := fromBlocks (fromBlocks B M 0 A) 0 0 (fromBlocks D N 0 C)
  have he : fromBlocks (fromBlocks B 0 0 D) (fromBlocks M 0 0 N) 0 (fromBlocks A 0 0 C) =
      Z.submatrix (Equiv.sumSumSumComm μ γ ι α) (Equiv.sumSumSumComm ν δ κ β) := by
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl
  unfold relativeRank
  rw [he, rankOf_submatrix_equiv, rankOf_fromBlocks_diagonal, rankOf_fromBlocks_diagonal,
    rankOf_fromBlocks_diagonal]
  ring

theorem relativeRank_add_le (A : Matrix ι κ R) (B : Matrix μ ν R) (M N : Matrix μ κ R) :
    p.relativeRank A B (M + N) ≤ p.relativeRank A B M + p.relativeRank A B N := by
  let P : Matrix (κ ⊕ κ) κ R := fromRows 1 1
  let Q : Matrix (ι ⊕ ι) ι R := fromRows 1 1
  let U : Matrix μ (μ ⊕ μ) R := fromCols 1 1
  let V : Matrix ν (ν ⊕ ν) R := fromCols 1 1
  have hc : fromBlocks A 0 0 A * P = Q * A := by
    simp [P, Q, fromBlocks_mul_fromRows, fromRows_mul]
  have hd : U * fromBlocks B 0 0 B = B * V := by
    simp [U, V, fromCols_mul_fromBlocks, Matrix.mul_fromCols]
  have he : U * (fromBlocks M 0 0 N * P) = M + N := by
    simp [U, P, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  rw [← he, ← relativeRank_diagonal]
  exact (p.relativeRank_mul_left _ _ _ _ _ _ hd).trans
    (p.relativeRank_mul_right _ _ _ _ _ _ hc)

theorem relativeRank_sum_le {I : Type*} (A : Matrix ι κ R) (B : Matrix μ ν R)
    (s : Finset I) (M : I → Matrix μ κ R) :
    p.relativeRank A B (∑ i ∈ s, M i) ≤ ∑ i ∈ s, p.relativeRank A B (M i) := by
  induction s using Finset.induction_on with
  | empty => simp [relativeRank_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p.relativeRank_add_le _ _ _ _).trans (add_le_add le_rfl ih)

end B0194.SylvesterRank
