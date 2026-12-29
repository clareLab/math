module

public import B0187.Rank.DiagonalBound

@[expose] public section

namespace B0187

noncomputable section

open Statements Matrix Filter Topology
open scoped Kronecker

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

abbrev fiveSize (n : ℕ → ℕ) (i : ℕ) := 5 * n i

def fiveEmbedding (x : RankUltraproduct k n ω) : RankUltraproduct k (fiveSize n) ω :=
  blockHom k n ω 5 (Matrix.diagonal fun i => if i = 0 then x else 1)

def diagonalSequence (X : MatrixSequence k n) : MatrixSequence k (fiveSize n) :=
  fun i => diagonalBlock (X i)

theorem fiveEmbedding_projection (X : MatrixSequence k n) :
    fiveEmbedding (projection k n ω X) = projection k _ ω (diagonalSequence X) := by
  let Y : ExpandedSequence k n 5 5 := fun i =>
    (blockDiagonal (fiveDiagonal (X i))).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  have he : blockProjection ω Y =
      Matrix.diagonal fun i => if i = 0 then projection k n ω X else 1 := by
    ext s t
    have hh : (fun i => Matrix.of fun (x y : Fin (n i)) => Y i (s, x) (t, y)) =
        if s = t then (if s = 0 then X else 1) else 0 := by
      funext i
      ext x y
      by_cases h : s = t <;> by_cases hs : s = 0 <;>
        simp [Y, fiveDiagonal, blockDiagonal_apply, h, hs]
      all_goals split_ifs <;> rfl
    simp only [blockProjection, Matrix.of_apply, hh, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [fiveEmbedding, ← he, blockHom_apply]
  rfl

theorem normalized_tensor_bounds (hn : ∀ i, 0 < n i) (X Y U V : MatrixSequence k n) (i : ℕ) :
    let l := expandedRank (tensorSequence (diagonalSequence X) (diagonalSequence Y) -
      tensorSequence (diagonalSequence U) (diagonalSequence V)) i
    let d := expandedRank (X - U) i + expandedRank (Y - V) i
    4 / 25 * d ≤ l ∧ l ≤ 5 / 25 * d := by
  have hi : (0 : ℝ) < n i := by exact_mod_cast hn i
  have hu := rank_tensor_sub_diagonalBlock_le (X i) (Y i)ᵀ (U i) (V i)ᵀ
  have hl := rank_tensor_sub_diagonalBlock_eq (X i) (Y i)ᵀ (U i) (V i)ᵀ
  rw [← transpose_sub, rank_transpose] at hu hl
  have h0 := Nat.cast_nonneg (α := ℝ) ((X i ⊗ₖ (Y i)ᵀ - U i ⊗ₖ (V i)ᵀ).rank)
  dsimp only [expandedRank, tensorSequence, diagonalSequence, Pi.sub_apply, squareSize, fiveSize]
  rw [diagonalBlock_transpose, diagonalBlock_transpose]
  have he (A B : Matrix (Fin (5 * n i) × Fin (5 * n i)) (Fin (5 * n i) × Fin (5 * n i)) k) :
      A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm -
        B.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (A - B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := rfl
  rw [he, rank_submatrix]
  push_cast
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

theorem entryRank_diagonal_bounds (hn : ∀ i, 0 < n i) (x y u v : RankUltraproduct k n ω) :
    let d := entryRank (quotientRank k n ω) (x - u) + entryRank (quotientRank k n ω) (y - v)
    let l := entryRank (quotientRank k (squareSize (fiveSize n)) ω)
      (tensorOperator (fiveEmbedding x) (fiveEmbedding y) -
        tensorOperator (fiveEmbedding u) (fiveEmbedding v))
    4 / 25 * d ≤ l ∧ l ≤ 5 / 25 * d := by
  have hn' (i : ℕ) : 0 < fiveSize n i := Nat.mul_pos (by decide) (hn i)
  have he (a : RankUltraproduct k n ω) :
      fiveEmbedding a = projection k _ ω (diagonalSequence (representative a)) := by
    rw [← fiveEmbedding_projection, projection_representative]
  dsimp only
  rw [he x, he y, he u, he v, tensorOperator_projection hn', tensorOperator_projection hn',
    ← map_sub]
  have hd := (entryRank_projection (ω := ω) (representative x - representative u) hn).add
    (entryRank_projection (ω := ω) (representative y - representative v) hn)
  simp only [map_sub, projection_representative] at hd
  have ht := entryRank_projection (ω := ω)
    (tensorSequence (diagonalSequence (representative x)) (diagonalSequence (representative y)) -
      tensorSequence (diagonalSequence (representative u)) (diagonalSequence (representative v)))
    (fun i => Nat.mul_pos (hn' i) (hn' i))
  have h := normalized_tensor_bounds hn (representative x) (representative y)
    (representative u) (representative v)
  exact ⟨le_of_tendsto_of_tendsto' (hd.const_mul _) ht (fun i => (h i).1),
    le_of_tendsto_of_tendsto' ht (hd.const_mul _) (fun i => (h i).2)⟩

theorem entryRank_inv_sub_inv {R : Type*} [Ring R] {r : RankFunction R}
    (hr : IsSylvesterRank r) (x y : Rˣ) :
    entryRank r ((x⁻¹).val - (y⁻¹).val) = entryRank r (x.val - y.val) := by
  have he (u v : Rˣ) : entryRank r ((u⁻¹).val - (v⁻¹).val) ≤ entryRank r (u.val - v.val) := by
    have hh : (u⁻¹).val - (v⁻¹).val = (u⁻¹).val * (v.val - u.val) * (v⁻¹).val := by
      rw [mul_sub, sub_mul, mul_assoc, Units.mul_inv, Units.inv_mul, mul_one, one_mul]
    rw [hh, ← hr.entryRank_neg (u.val - v.val), neg_sub]
    exact (hr.entryRank_mul_le_left _ _).trans (hr.entryRank_mul_le_right _ _)
  exact le_antisymm (he x y) (by simpa only [inv_inv] using he x⁻¹ y⁻¹)

end

end B0187
