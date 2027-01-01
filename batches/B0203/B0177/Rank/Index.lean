module

public import B0177.Rank.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0177

open Matrix

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R)

noncomputable def rankOn {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ R) : ℝ :=
  r.rank (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)

variable {ι κ ι' κ' μ : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]

theorem rankOn_eq {m n : ℕ} (M : Matrix ι κ R) (e₁ : Fin m ≃ ι) (e₂ : Fin n ≃ κ) :
    r.rankOn M = r.rank (M.submatrix e₁ e₂) := by
  have h : M.submatrix e₁ e₂ =
      (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm).submatrix
        (e₁.trans (Fintype.equivFin ι)) (e₂.trans (Fintype.equivFin κ)) := by
    ext i j
    simp
  rw [h, r.rank_submatrix_equiv]
  rfl

theorem rankOn_submatrix_equiv (M : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    r.rankOn (M.submatrix e₁ e₂) = r.rankOn M :=
  (r.rankOn_eq M ((Fintype.equivFin ι').symm.trans e₁) ((Fintype.equivFin κ').symm.trans e₂)).symm

theorem rankOn_fin {m n : ℕ} (M : RM R m n) : r.rankOn M = r.rank M :=
  r.rank_submatrix_equiv M _ _

theorem rankOn_nonneg (M : Matrix ι κ R) : 0 ≤ r.rankOn M := r.rank_nonneg _

theorem rankOn_zero : r.rankOn (0 : Matrix ι κ R) = 0 := by
  have h : (0 : Matrix ι κ R).submatrix (Fintype.equivFin ι).symm
      (Fintype.equivFin κ).symm = 0 := by
    ext i j
    simp
  rw [rankOn, h]
  exact r.rank_zero _ _

theorem rankOn_mul_le_left (A : Matrix ι κ R) (B : Matrix κ μ R) :
    r.rankOn (A * B) ≤ r.rankOn A := by
  rw [rankOn, rankOn, ← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin κ).symm _]
  exact r.rank_mul_le_left _ _

theorem rankOn_mul_le_right (A : Matrix ι κ R) (B : Matrix κ μ R) :
    r.rankOn (A * B) ≤ r.rankOn B := by
  rw [rankOn, rankOn, ← Matrix.submatrix_mul_equiv A B _ (Fintype.equivFin κ).symm _]
  exact r.rank_mul_le_right _ _

theorem rankOn_fromBlocks_zero (A : Matrix ι κ R) (B : Matrix ι' κ' R) :
    r.rankOn (fromBlocks A 0 0 B) = r.rankOn A + r.rankOn B := by
  have h : fromBlocks (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm) 0 0
      (B.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm) =
      (fromBlocks A 0 0 B).submatrix
        (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm)
        (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm) := by
    ext (i | i) (j | j) <;> simp
  rw [r.rankOn_eq (fromBlocks A 0 0 B)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm)),
    rankOn, rankOn, ← r.rank_directSum, directSum, h, Matrix.submatrix_submatrix]
  rfl

theorem le_rankOn_fromBlocks (A : Matrix ι κ R) (C : Matrix ι κ' R) (B : Matrix ι' κ' R) :
    r.rankOn A + r.rankOn B ≤ r.rankOn (fromBlocks A C 0 B) := by
  have h : fromBlocks (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
      (C.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ').symm) 0
      (B.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm) =
      (fromBlocks A C 0 B).submatrix
        (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm)
        (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm) := by
    ext (i | i) (j | j) <;> simp
  rw [r.rankOn_eq (fromBlocks A C 0 B)
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin ι).symm (Fintype.equivFin ι').symm))
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Fintype.equivFin κ).symm (Fintype.equivFin κ').symm)),
    rankOn, rankOn]
  have := r.le_rank_upperTriangular
    (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (C.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ').symm)
    (B.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin κ').symm)
  rw [upperTriangular, h, Matrix.submatrix_submatrix] at this
  exact this

theorem rankOn_mul_of_isUnit [DecidableEq ι] [DecidableEq κ] (P : Matrix ι ι R)
    (M : Matrix ι κ R) (Q : Matrix κ κ R) (P' : Matrix ι ι R) (Q' : Matrix κ κ R)
    (hP : P' * P = 1) (hQ : Q * Q' = 1) : r.rankOn (P * M * Q) = r.rankOn M := by
  refine le_antisymm ((r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)) ?_
  have h : M = P' * (P * M * Q) * Q' := by
    rw [Matrix.mul_assoc P' (P * M * Q) Q', Matrix.mul_assoc (P * M) Q Q', hQ, Matrix.mul_one,
      ← Matrix.mul_assoc, hP, Matrix.one_mul]
  calc r.rankOn M = r.rankOn (P' * (P * M * Q) * Q') := by rw [← h]
    _ ≤ r.rankOn (P * M * Q) := (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)

end SylvesterRank

end B0177
