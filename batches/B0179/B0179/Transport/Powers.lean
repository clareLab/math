module

public import B0179.Transport.Restriction

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

namespace SylvesterRank

open B0177.SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R) {n : ℕ}

theorem rank_pow_commutator (U J : RM R n n) (k : ℕ) :
    r.rank (U ^ k * J - J * U ^ k) ≤ k * r.rank (U * J - J * U) := by
  induction k with
  | zero => simp [SylvesterRank.rank_zero]
  | succ k ih =>
    rw [pow_succ, Nat.cast_add_one, add_mul, one_mul, show U ^ k * U * J - J * (U ^ k * U) =
      (U ^ k * J - J * U ^ k) * U + U ^ k * (U * J - J * U) by noncomm_ring]
    exact (r.rank_add_le _ _).trans (add_le_add ((r.rank_mul_le_left _ _).trans ih)
      (r.rank_mul_le_right _ _))

theorem rank_pow_inverse (U V : RM R n n) (k : ℕ) :
    r.rank (1 - V ^ k * U ^ k) ≤ k * r.rank (1 - V * U) := by
  induction k with
  | zero => simp [SylvesterRank.rank_zero]
  | succ k ih =>
    rw [pow_succ V, pow_succ' U, Nat.cast_add_one, add_mul, one_mul,
      show 1 - V ^ k * V * (U * U ^ k) = 1 - V ^ k * U ^ k + V ^ k * (1 - V * U) * U ^ k by
        noncomm_ring]
    exact (r.rank_add_le _ _).trans (add_le_add ih
      ((r.rank_mul_le_left _ _).trans (r.rank_mul_le_right _ _)))

theorem dim_ker_pow_le (U V : RM R n n) (k : ℕ) :
    (ker (U ^ k)).dim r ≤ k * r.rank (1 - V * U) := by
  rw [← imageDim_one]
  refine le_trans (imageDim_le_of_eq r _ (B := 1 - V ^ k * U ^ k) ?_)
    (SylvesterRank.rank_pow_inverse r U V k)
  intro M _ _ x hx
  rw [mem_ker_sol] at hx
  rw [sub_smulVec, mul_smulVec, hx, smulVec_zero, sub_zero]

theorem dim_ker_mul_le (A B : RM R n n) :
    (ker (A * B)).dim r ≤ (ker A).dim r + (ker B).dim r := by
  rw [dim_eq_kernel_add_map r B, add_comm]
  apply add_le_add
  · refine dim_le_of_implies r fun M _ _ z hz => ?_
    rw [mem_map_sol] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [mem_ker_sol, mul_smulVec] at hx
    exact (mem_ker_sol _ _).mpr hx
  · refine dim_le_of_implies r fun M _ _ z hz => ?_
    exact (mem_ker_sol _ _).mpr ((mem_kernel_sol _ _ _).mp hz).2

theorem dim_ker_sub_pow_le (U V : RM R n n) (j k : ℕ) :
    (ker (U ^ (j + k) - U ^ j)).dim r ≤
      j * r.rank (1 - V * U) + (ker (U ^ k - 1)).dim r := by
  rw [pow_add, show U ^ j * U ^ k - U ^ j = U ^ j * (U ^ k - 1) by
    rw [Matrix.mul_sub, Matrix.mul_one]]
  exact (SylvesterRank.dim_ker_mul_le r _ _).trans
    (add_le_add (SylvesterRank.dim_ker_pow_le r U V j) le_rfl)

end SylvesterRank

end B0179
