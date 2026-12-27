module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {m n o : Type*}

theorem rank_add_le [Fintype n] (A B : Matrix m n k) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext fun x => Matrix.add_mulVec A B x
  rw [e]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_neg [Fintype n] (A : Matrix m n k) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have e : (-A).mulVecLin = -A.mulVecLin := LinearMap.ext fun x => Matrix.neg_mulVec x A
  rw [e, LinearMap.range_neg]

theorem rank_sub_le [Fintype n] (A B : Matrix m n k) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg, ← rank_neg B]
  exact rank_add_le A (-B)

theorem rank_sub_comm [Fintype n] (A B : Matrix m n k) : (A - B).rank = (B - A).rank := by
  rw [← rank_neg, neg_sub]

theorem rank_sub_le_sub_add_sub [Fintype n] (A B C : Matrix m n k) :
    (A - C).rank ≤ (A - B).rank + (B - C).rank := by
  rw [show A - C = (A - B) + (B - C) by abel]
  exact rank_add_le _ _

theorem rank_mul_sub_mul_le [Fintype n] [Fintype o] (A C : Matrix m n k) (B D : Matrix n o k) :
    (A * B - C * D).rank ≤ (A - C).rank + (B - D).rank := by
  rw [show A * B - C * D = (A - C) * B + C * (B - D) by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel]
  exact (rank_add_le _ _).trans
    (add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

theorem rank_units_mul [Fintype m] [DecidableEq m] [Fintype n] (U : GL m k) (A : Matrix m n k) :
    ((U : Matrix m m k) * A).rank = A.rank :=
  rank_mul_eq_right_of_isUnit_det _ A (isUnits_det_units U)

theorem rank_mul_units [Fintype n] [DecidableEq n] (A : Matrix m n k) (U : GL n k) :
    (A * (U : Matrix n n k)).rank = A.rank :=
  rank_mul_eq_left_of_isUnit_det _ A (isUnits_det_units U)

theorem rank_inv_sub_inv [Fintype n] [DecidableEq n] (A B : GL n k) :
    (((A⁻¹ : GL n k) : Matrix n n k) - ((B⁻¹ : GL n k) : Matrix n n k)).rank =
      ((A : Matrix n n k) - B).rank := by
  have e : ((A⁻¹ : GL n k) : Matrix n n k) * ((B : Matrix n n k) - A) *
      ((B⁻¹ : GL n k) : Matrix n n k) =
      ((A⁻¹ : GL n k) : Matrix n n k) - ((B⁻¹ : GL n k) : Matrix n n k) := by
    rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
  rw [← e, rank_mul_units, rank_units_mul, rank_sub_comm]

theorem rank_units_sub_one [Fintype n] [DecidableEq n] (A : GL n k) :
    ((A : Matrix n n k) - 1).rank = (((A⁻¹ : GL n k) : Matrix n n k) - 1).rank := by
  have h := rank_inv_sub_inv A 1
  simp only [inv_one, Units.val_one] at h
  exact h.symm

theorem exists_units_rank_sub_le [Fintype n] [DecidableEq n] (A : Matrix n n k) :
    ∃ B : GL n k, ((B : Matrix n n k) - A).rank ≤ Fintype.card n - A.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := A.exists_rank_normal_form
  set N : Matrix n n k := (fromBlocks 1 0 0 0).submatrix e e with hN
  have hNN : N * N = N := by
    rw [hN, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  have hdetV : IsUnit V.det := (isUnit_iff_isUnit_det _).1 hV
  have hdetU : IsUnit U.det := (isUnit_iff_isUnit_det _).1 hU
  have hrank : N.rank = A.rank := by
    rw [← h, rank_mul_eq_left_of_isUnit_det U _ hdetU, rank_mul_eq_right_of_isUnit_det V A hdetV]
  have hsyl := Matrix.rank_mul_ge (1 - N) N
  rw [sub_mul, one_mul, hNN, sub_self, Matrix.rank_zero, zero_add, hrank] at hsyl
  have hA : A =
      ((hV.unit⁻¹ : GL n k) : Matrix n n k) * N * ((hU.unit⁻¹ : GL n k) : Matrix n n k) := by
    rw [← h]
    calc A = (((hV.unit⁻¹ : GL n k) : Matrix n n k) * V) * A *
          (U * ((hU.unit⁻¹ : GL n k) : Matrix n n k)) := by
            rw [hV.val_inv_mul, hU.mul_val_inv, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  refine ⟨hV.unit⁻¹ * hU.unit⁻¹, ?_⟩
  have e2 : (((hV.unit⁻¹ * hU.unit⁻¹ : GL n k)) : Matrix n n k) - A =
      ((hV.unit⁻¹ : GL n k) : Matrix n n k) * (1 - N) * ((hU.unit⁻¹ : GL n k) : Matrix n n k) := by
    rw [hA, Units.val_mul]
    noncomm_ring
  rw [e2, rank_mul_units, rank_units_mul]
  omega

end B0163
