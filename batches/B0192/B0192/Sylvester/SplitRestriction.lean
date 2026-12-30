module

public import B0192.Sylvester.BlockRestriction
public import B0192.Hughes.IncidenceCharacter

public section

namespace B0192

open Matrix
open LinearMap (range ker)

variable {D F : Type*} [DivisionRing D] [DivisionRing F]
  {I : Type*} [Fintype I] [DecidableEq I] {ι κ : I → Type*}
  [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {μ : Type*} [Fintype μ]

theorem columnRank_blockDiagonal'_of_split (W : ∀ i, Matrix (ι i) (κ i) D)
    (L : ∀ i, Matrix (κ i) (ι i) D) (h : ∀ i, L i * W i = 1) :
    columnRank (blockDiagonal' W) = Fintype.card (Σ i, κ i) := by
  have he : blockDiagonal' L * blockDiagonal' W = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [mul_blockDiagonal'_apply]
    by_cases hij : i = j
    · subst j
      have hh := congrArg (fun M => M a b) (h i)
      simpa [Matrix.mul_apply, Matrix.one_apply] using hh
    · rw [Finset.sum_eq_zero (fun k _ => by rw [blockDiagonal'_apply_ne _ _ _ hij, zero_mul]),
        Matrix.one_apply, ite_eq_right]
      exact fun he => hij (congrArg Sigma.fst he)
  have hl := columnRank_mul_le_right (blockDiagonal' L) (blockDiagonal' W)
  rw [he, columnRank_one] at hl
  exact le_antisymm (columnRank_le_card _) hl

theorem columnRank_le_of_split_restriction
    {X : Matrix (Σ i, ι i) (Σ i, ι i) D} {P Q : Matrix μ (Σ i, ι i) D}
    {P' Q' : Matrix μ (Σ i, ι i) F}
    (hk : range (mulVecRight X) = ker (mulVecRight (P + Q)))
    (Y : ∀ i, Matrix (ι i) (κ i) D) (Z : ∀ i, Matrix (κ i) (Σ i, ι i) D)
    (B : ∀ i, Matrix (ι i) (κ i) F) (L : ∀ i, Matrix (κ i) (ι i) F)
    (hw : ∀ i, X.submatrix (Sigma.mk i) id = Y i * Z i) (hl : ∀ i, L i * B i = 1)
    (ha : ∀ R : Matrix μ μ D, R * ((P + Q) * blockDiagonal' Y) = 0 →
      R * (Q * blockDiagonal' Y) = 0)
    (hr : columnRank (fromCols (P' * blockDiagonal' B) (Q' * blockDiagonal' B)) ≤
      columnRank (fromCols (P * blockDiagonal' Y) (Q * blockDiagonal' Y))) :
    columnRank (P' + Q') ≤ columnRank (P + Q) := by
  have hy : ker (mulVecRight (P + Q)) ≤ range (mulVecRight (blockDiagonal' Y)) := by
    rw [← hk, range_blockDiagonal'_iff]
    exact fun i => (range_mulVecRight_le_iff _ _).mpr ⟨Z i, hw i⟩
  have he := (columnRank_restriction _ _).2.mpr hy
  have hh := (columnRank_restriction (P' + Q') (blockDiagonal' B)).1
  rw [columnRank_blockDiagonal'_of_split B L hl, Matrix.add_mul] at hh
  rw [Matrix.add_mul] at he
  have hu := columnRank_le_card (blockDiagonal' Y)
  have hn := columnRank_fromCols_le_of_annihilator (P * blockDiagonal' Y)
    (Q * blockDiagonal' Y) (fun R h => ha R (by rw [Matrix.add_mul]; exact h))
  have hm := columnRank_add_le_fromCols (P' * blockDiagonal' B) (Q' * blockDiagonal' B)
  omega

end B0192
