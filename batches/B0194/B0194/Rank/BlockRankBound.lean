module

public import B0194.Rank.DiagonalPresentation

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

universe u

variable {R : Type*} [Ring R] {I O : Type u} [Fintype I] [Fintype O]
  {J K E : I → Type u} {V W F : O → Type u}
  [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Fintype (E i)]
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]
  (p : SylvesterRank R) (A : ∀ i, Matrix (E i) (J i) R) (B : ∀ i, Matrix (E i) (K i) R)
  (C : ∀ i, Matrix (F i) (V i) R) (D : ∀ i, Matrix (F i) (W i) R)

theorem relativeRank_block_le (a : I) (b : O) (M : Matrix (V b) (J a) R) :
    p.relativeRank (fromCols (blockDiagonal' A) (blockDiagonal' B)) (blockDiagonal' D)
      (fromCols (blockDiagonal' C * (inclusion R V b * M * projection R J a)) 0) ≤
    p.relativeRank (fromCols (A a) (B a)) (D b) (fromCols (C b * M) 0) := by
  let P := fromBlocks (projection R J a) 0 0 (projection R K a)
  have he : fromCols (A a) (B a) * P =
      projection R E a * fromCols (blockDiagonal' A) (blockDiagonal' B) := by
    simp [P, fromCols_mul_fromBlocks, Matrix.mul_fromCols, projection_diagonal]
  have hf : fromCols (blockDiagonal' C * (inclusion R V b * M * projection R J a))
      (0 : Matrix (Σ i, F i) (Σ i, K i) R) =
      inclusion R F b * (fromCols (C b * M) (0 : Matrix (F b) (K a) R) * P) := by
    simp [P, fromCols_mul_fromBlocks, Matrix.mul_fromCols, ← Matrix.mul_assoc,
      diagonal_inclusion]
  rw [hf]
  exact (p.relativeRank_mul_left _ _ _ _ _ _ (diagonal_inclusion b D).symm).trans
    (p.relativeRank_mul_right _ _ _ _ _ _ he)

theorem rankOf_le_of_blocks {T : Type*} (s : Finset T) (a : T → I) (b : T → O)
    (M : ∀ t, Matrix (V (b t)) (J (a t)) R)
    (N : Matrix (Σ i, V i) (Σ i, J i) R)
    (he : N = ∑ t ∈ s, inclusion R V (b t) * M t * projection R J (a t)) :
    p.rankOf N ≤ Fintype.card (Σ i, J i) - (∑ i, p.ppLength (A i) (B i)) +
      (∑ i, p.ppLength (C i) (D i)) +
      ∑ t ∈ s, p.relativeRank (fromCols (A (a t)) (B (a t))) (D (b t))
        (fromCols (C (b t) * M t) 0) := by
  let L := fun t => inclusion R V (b t) * M t * projection R J (a t)
  let Z := fun t => fromCols (blockDiagonal' C * L t)
    (0 : Matrix (Σ i, F i) (Σ i, K i) R)
  have hz : fromCols (blockDiagonal' C * N) (0 : Matrix (Σ i, F i) (Σ i, K i) R) =
      ∑ t ∈ s, Z t := by
    rw [he, Matrix.mul_sum]
    ext i (j | j) <;> simp [Matrix.sum_apply, Z, L]
  have h := p.rankOf_le_ppLength_add_relativeRank (blockDiagonal' A) (blockDiagonal' B)
    (blockDiagonal' C) (blockDiagonal' D) N
  rw [ppLength_diagonal, ppLength_diagonal, hz] at h
  exact h.trans (add_le_add le_rfl ((p.relativeRank_sum_le _ _ s Z).trans
    (Finset.sum_le_sum fun t _ => p.relativeRank_block_le A B C D _ _ (M t))))

end B0194.SylvesterRank
