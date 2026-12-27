module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0044

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F]

theorem rank_add_le (X Y : Matrix ι ι F) : (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_mul_sub_mul_le (X U X' U' : Matrix ι ι F) :
    (X * U - X' * U').rank ≤ (X - X').rank + (U - U').rank := by
  rw [show X * U - X' * U' = (X - X') * U + X' * (U - U') by rw [sub_mul, mul_sub]; abel]
  exact (rank_add_le _ _).trans
    (add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))

theorem rank_le_one_of_eq_mul (M : Matrix ι ι F) (u v : ι → F) (h : ∀ i j, M i j = u i * v j) :
    M.rank ≤ 1 := by
  rw [show M = Matrix.vecMulVec u v from Matrix.ext fun i j => (h i j).trans rfl]
  exact Matrix.rank_vecMulVec_le u v

variable [DecidableEq ι]

theorem rank_sub_comm (X Y : Matrix ι ι F) : (X - Y).rank = (Y - X).rank :=
  le_antisymm (by simpa using Matrix.rank_mul_le_right (-1 : Matrix ι ι F) (Y - X))
    (by simpa using Matrix.rank_mul_le_right (-1 : Matrix ι ι F) (X - Y))

theorem rank_pow_sub_pow_le (X X' : Matrix ι ι F) (k : ℕ) :
    (X ^ k - X' ^ k).rank ≤ k * (X - X').rank := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    linarith [rank_mul_sub_mul_le (X ^ k) X (X' ^ k) X']

theorem rank_commutator_pow_le (A B A' B' : Matrix ι ι F) (hc : A' * B' = B' * A') (L : ℕ) :
    (A ^ L * B ^ L - B ^ L * A ^ L).rank ≤ 2 * L * ((A - A').rank + (B - B').rank) := by
  rw [show A ^ L * B ^ L - B ^ L * A ^ L =
      (A ^ L * B ^ L - A' ^ L * B' ^ L) + (B' ^ L * A' ^ L - B ^ L * A ^ L) by
    rw [(Commute.pow_pow hc L L).eq]; abel]
  linarith [rank_add_le (A ^ L * B ^ L - A' ^ L * B' ^ L) (B' ^ L * A' ^ L - B ^ L * A ^ L),
    rank_sub_comm (B' ^ L * A' ^ L) (B ^ L * A ^ L),
    rank_mul_sub_mul_le (A ^ L) (B ^ L) (A' ^ L) (B' ^ L),
    rank_mul_sub_mul_le (B ^ L) (A ^ L) (B' ^ L) (A' ^ L),
    rank_pow_sub_pow_le A A' L, rank_pow_sub_pow_le B B' L]

theorem card_le_rank_of_cols {κ : Type*} [Fintype κ] (M : Matrix ι ι F) (c s : κ → ι)
    (w : κ → F) (hs : Function.Injective s) (hw : ∀ t, w t ≠ 0)
    (h : ∀ t i, M i (c t) = if i = s t then w t else 0) :
    Fintype.card κ ≤ M.rank := by
  have hcol : (fun t => M.col (c t)) =
      fun t => Units.mk0 (w t) (hw t) • Pi.basisFun F ι (s t) := by
    funext t i
    rw [Matrix.col_apply, h, Units.smul_def, Units.val_mk0, Pi.smul_apply, Pi.basisFun_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hli : LinearIndependent F fun t => M.col (c t) := by
    rw [hcol]
    exact ((Pi.basisFun F ι).linearIndependent.comp s hs).units_smul _
  rw [Matrix.rank_eq_finrank_span_cols, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨c t, rfl⟩))

end B0044
