module

public import B0189.Haemers.IndependentSet
public import B0189.MagicSquare.Dimension

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.Pencil

variable {R : Type} [Ring R] (ρ : SylvesterMatrixRank R)
  (hf : ∀ {m n} (A : B0177.RM R m n), ρ.rank A = 0 → A = 0)

theorem cyclic_rank {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ R) (Y : Matrix κ ι R) (h : X * Y * X = X) :
    rankOf (ofRank ρ) (X * Y) = rankOf (ofRank ρ) (Y * X) := by
  have hl := rankOf_mul_le_left (ofRank ρ) (X * Y) X
  have hr := rankOf_mul_le_right (ofRank ρ) X (Y * X)
  rw [h] at hl
  rw [← Matrix.mul_assoc, h] at hr
  exact le_antisymm ((rankOf_mul_le_left _ _ _).trans hr)
    ((rankOf_mul_le_right _ _ _).trans hl)

theorem orthogonal_rank {k : ℕ} (X Y : B0177.RM R k k)
    (hx : X * X = X) (hy : Y * Y = Y) (h : X * Y = 0) (g : Y * X = 0) :
    ρ.rank (X + Y) = ρ.rank X + ρ.rank Y := by
  have he : fromCols X Y * fromRows X Y * fromCols X Y = fromCols X Y := by
    rw [Matrix.mul_assoc, Matrix.fromRows_mul_fromCols, Matrix.fromCols_mul_fromBlocks]
    simp [hx, hy, h, g]
  have hr := cyclic_rank ρ _ _ he
  rw [Matrix.fromCols_mul_fromRows, Matrix.fromRows_mul_fromCols, hx, hy, h, g,
    rankOf_fromBlocks_zero, rankOf_fin, rankOf_fin, rankOf_fin] at hr
  exact hr

def matrixDimension (k : ℕ)
    (hs : ∀ {m n} (A : B0177.RM R m n), ρ.rank A = 0 → A = 0) :
    IdempotentDimension (B0177.RM R k k) where
  dim A := ρ.rank A
  faithful _ h := hs _ h
  add := fun {_ _} => orthogonal_rank ρ _ _
  cyclic := by
    intro X Y h
    have hc := cyclic_rank ρ X Y h
    rw [rankOf_fin, rankOf_fin] at hc
    exact hc

theorem dimension_one (k : ℕ) : (matrixDimension ρ k hf).dim 1 = k :=
  (sylvesterRank ρ).rank_one_eq k

theorem rank_of_retraction {k : ℕ} (X : B0177.RM R k 1) (Y : B0177.RM R 1 k)
    (h : Y * X = 1) : ρ.rank (X * Y) = 1 := by
  have hxy : X * Y * X = X := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  have hρ := cyclic_rank ρ X Y hxy
  rw [h, rankOf_fin, rankOf_fin] at hρ
  exact hρ.trans ρ.one

end B0189.FittingPencil

end
