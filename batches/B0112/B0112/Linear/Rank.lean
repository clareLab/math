module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0112

open Matrix

variable {F : Type*} [Field F] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

omit [Fintype m] in
theorem rank_add_le (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype m] in
theorem rank_neg [DecidableEq n] (A : Matrix m n F) : (-A).rank = A.rank := by
  have h₁ : (-A).rank ≤ A.rank := by
    have e : -A = A * (-1 : Matrix n n F) := by simp
    rw [e]
    exact rank_mul_le_left _ _
  have h₂ : A.rank ≤ (-A).rank := by
    have e : A = (-A) * (-1 : Matrix n n F) := by simp
    conv_lhs => rw [e]
    exact rank_mul_le_left _ _
  exact le_antisymm h₁ h₂

omit [Fintype m] in
theorem rank_sub_le [DecidableEq n] (A B : Matrix m n F) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (rank_add_le _ _).trans (by rw [rank_neg])

omit [Fintype m] in
theorem rank_sub_comm [DecidableEq n] (A B : Matrix m n F) : (A - B).rank = (B - A).rank := by
  rw [← neg_sub, rank_neg]

omit [Fintype m] in
theorem rank_smul_le [DecidableEq n] (c : F) (A : Matrix m n F) : (c • A).rank ≤ A.rank := by
  have e : c • A = A * (c • (1 : Matrix n n F)) := by simp
  rw [e]
  exact rank_mul_le_left _ _

omit [Fintype m] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype m] in
theorem rank_sub_le_add [DecidableEq n] (A B C : Matrix m n F) :
    (A - C).rank ≤ (A - B).rank + (B - C).rank := by
  have e : A - C = (A - B) + (B - C) := by abel
  rw [e]
  exact rank_add_le _ _

omit [Fintype m] in
theorem rank_mul_sub_mul_le [DecidableEq n] (P P' : Matrix m n F) (Q Q' : Matrix n n F) :
    (P * Q - P' * Q').rank ≤ (P - P').rank + (Q - Q').rank := by
  have e : P * Q - P' * Q' = (P - P') * Q + P' * (Q - Q') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  exact (rank_add_le _ _).trans (add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

theorem rank_pow_sub_pow_le [DecidableEq n] (X Y : Matrix n n F) (a : ℕ) :
    (X ^ a - Y ^ a).rank ≤ a * (X - Y).rank := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ]
    calc _ ≤ (X ^ a - Y ^ a).rank + (X - Y).rank := rank_mul_sub_mul_le _ _ _ _
      _ ≤ a * (X - Y).rank + (X - Y).rank := Nat.add_le_add_right ih _
      _ = (a + 1) * (X - Y).rank := by ring

omit [Fintype m] in
theorem eq_zero_of_rank_eq_zero (A : Matrix m n F) (h : A.rank = 0) : A = 0 := by
  unfold Matrix.rank at h
  have h₁ : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  have h₂ : A.mulVecLin = 0 := LinearMap.range_eq_bot.1 h₁
  classical
  ext i j
  have h₃ := congrArg (fun f => f (Pi.single j 1) i) h₂
  simpa [Matrix.mulVec_single] using h₃

end B0112
