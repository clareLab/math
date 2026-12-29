module

public import B0183.LinearAlgebra.TriangularRank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section

namespace B0183

open Matrix

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

theorem mul_borderedMatrix (s : R) (D : Matrix ι ι R) (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    fromBlocks (s • (1 : Matrix ι ι R)) (-P) 0 (1 : Matrix κ κ R) *
      fromBlocks D P (-Q) (s • (1 : Matrix κ κ R)) =
        fromBlocks (s • D + P * Q) 0 (-Q) (s • (1 : Matrix κ κ R)) := by
  rw [fromBlocks_multiply]
  simp [Matrix.smul_mul, Matrix.mul_smul]

theorem det_borderedMatrix (s : R) (D : Matrix ι ι R) (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    s ^ Fintype.card ι * (fromBlocks D P (-Q) (s • (1 : Matrix κ κ R))).det =
      (s • D + P * Q).det * s ^ Fintype.card κ := by
  have he := congrArg Matrix.det (mul_borderedMatrix s D P Q)
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul,
    det_one, mul_one] using he

theorem det_borderedMatrix_dvd [IsDomain R] {s : R} (hs : s ≠ 0) (D : Matrix ι ι R)
    (P : Matrix ι κ R) (Q : Matrix κ ι R) (h : Fintype.card κ < Fintype.card ι) :
    s * (fromBlocks D P (-Q) (s • (1 : Matrix κ κ R))).det ∣ (s • D + P * Q).det := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  have he := det_borderedMatrix s D P Q
  rw [hn, pow_add, pow_succ, mul_assoc, mul_assoc, mul_comm _ (s ^ Fintype.card κ)] at he
  have h' := mul_left_cancel₀ (pow_ne_zero _ hs) he
  exact ⟨s ^ n, by rw [← h', mul_assoc, mul_comm (s ^ n)]⟩

theorem rank_borderedMatrix_le {K : Type u} [Field K] {s : K} (hs : s ≠ 0)
    (D : Matrix ι ι K) (P : Matrix ι κ K) (Q : Matrix κ ι K) :
    (fromBlocks D P (-Q) (s • (1 : Matrix κ κ K))).rank ≤
      (s • D + P * Q).rank + Fintype.card κ := by
  let L := fromBlocks (s • (1 : Matrix ι ι K)) (-P) 0 (1 : Matrix κ κ K)
  have hL : IsUnit L.det := by
    unfold L
    rw [det_fromBlocks_zero₂₁, det_smul, det_one, det_one, mul_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hs)
  rw [← rank_mul_eq_right_of_isUnit_det L _ hL, mul_borderedMatrix]
  obtain ⟨A, B, hAB⟩ := exists_eq_mul_of_rank (s • D + P * Q)
  let M := fromBlocks A 0 0 (1 : Matrix κ κ K)
  let N := fromBlocks B 0 (-Q) (s • (1 : Matrix κ κ K))
  have he : fromBlocks (s • D + P * Q) 0 (-Q) (s • (1 : Matrix κ κ K)) = M * N := by
    unfold M N
    rw [fromBlocks_multiply]
    simp only [← hAB, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [he]
  refine (rank_mul_le_left M N).trans (M.rank_le_card_width.trans ?_)
  rw [Fintype.card_sum, Fintype.card_fin]

end B0183
