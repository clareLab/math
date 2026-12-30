module

public import B0187.Rank.BlockHom

@[expose] public section

namespace B0187

noncomputable section

open Statements Matrix Filter Topology
open scoped Kronecker

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

abbrev squareSize (n : ℕ → ℕ) (i : ℕ) := n i * n i

def tensorSequence (X Y : MatrixSequence k n) : MatrixSequence k (squareSize n) :=
  fun i => (X i ⊗ₖ (Y i)ᵀ).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem tensorSequence_mul (X Y Z W : MatrixSequence k n) :
    tensorSequence X Y * tensorSequence Z W = tensorSequence (X * Z) (W * Y) := by
  funext i
  simp only [tensorSequence, Pi.mul_apply, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul,
    transpose_mul]

theorem tensorSequence_one :
    tensorSequence (1 : MatrixSequence k n) 1 = 1 := by
  funext i
  simp only [tensorSequence, Pi.one_apply, transpose_one, one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem tensorSequence_sub_left (X Y Z : MatrixSequence k n) :
    tensorSequence X Z - tensorSequence Y Z = tensorSequence (X - Y) Z := by
  funext i
  ext x y
  simp [tensorSequence, kroneckerMap_apply, sub_mul]

theorem tensorSequence_sub_right (X Y Z : MatrixSequence k n) :
    tensorSequence X Y - tensorSequence X Z = tensorSequence X (Y - Z) := by
  funext i
  ext x y
  simp [tensorSequence, kroneckerMap_apply, mul_sub]

theorem expandedRank_tensorSequence (X Y : MatrixSequence k n) :
    expandedRank (tensorSequence X Y) = fun i => expandedRank X i * expandedRank Y i := by
  funext i
  simp only [expandedRank, tensorSequence, rank_submatrix, rank_kronecker, rank_transpose,
    squareSize, Nat.cast_mul, div_mul_div_comm]

theorem entryRank_tensorSequence (hn : ∀ i, 0 < n i) (X Y : MatrixSequence k n) :
    entryRank (quotientRank k (squareSize n) ω)
      (projection k _ ω (tensorSequence X Y)) =
      entryRank (quotientRank k n ω) (projection k n ω X) *
      entryRank (quotientRank k n ω) (projection k n ω Y) := by
  have ht := entryRank_projection (ω := ω) (tensorSequence X Y) (fun i => Nat.mul_pos (hn i) (hn i))
  rw [expandedRank_tensorSequence] at ht
  exact tendsto_nhds_unique ht ((entryRank_projection X hn).mul (entryRank_projection Y hn))

theorem projection_tensorSequence_congr (hn : ∀ i, 0 < n i) {X Y Z W : MatrixSequence k n}
    (hx : projection k n ω X = projection k n ω Z) (hy : projection k n ω Y = projection k n ω W) :
    projection k _ ω (tensorSequence X Y) = projection k _ ω (tensorSequence Z W) := by
  have hf := isFaithful_quotientRank (k := k) (ω := ω) (n := squareSize n)
    (fun i => Nat.mul_pos (hn i) (hn i))
  have hr := isSylvesterRank_quotientRank (k := k) (ω := ω) hn
  trans projection k _ ω (tensorSequence Z Y)
  · rw [← sub_eq_zero, ← map_sub, tensorSequence_sub_left]
    apply hf
    change entryRank (quotientRank k (squareSize n) ω)
      (projection k _ ω (tensorSequence (X - Z) Y)) = 0
    rw [entryRank_tensorSequence hn, map_sub, hx, sub_self, hr.entryRank_zero,
      zero_mul]
  · rw [← sub_eq_zero, ← map_sub, tensorSequence_sub_right]
    apply hf
    change entryRank (quotientRank k (squareSize n) ω)
      (projection k _ ω (tensorSequence Z (Y - W))) = 0
    rw [entryRank_tensorSequence hn, map_sub, hy, sub_self, hr.entryRank_zero,
      mul_zero]

end

end B0187
