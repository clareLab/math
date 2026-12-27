module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0050

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F]

theorem rank_add_le (X Y : Matrix ι ι F) : (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable [DecidableEq ι]

theorem rank_neg (X : Matrix ι ι F) : (-X).rank = X.rank :=
  le_antisymm (by simpa using Matrix.rank_mul_le_right (-1 : Matrix ι ι F) X)
    (by simpa using Matrix.rank_mul_le_right (-1 : Matrix ι ι F) (-X))

theorem rank_commutator_le (P Q : Matrix ι ι F) : (P * Q - Q * P).rank ≤ 2 * Q.rank := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact (rank_add_le _ _).trans (by
    linarith [Matrix.rank_mul_le_right P Q, Matrix.rank_mul_le_left (-Q) P, rank_neg Q])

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

theorem rank_le_card_of_cols (M : Matrix ι ι F) (s : Finset ι) (h : ∀ j ∉ s, M.col j = 0) :
    M.rank ≤ s.card := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
    ((finrank_span_finset_le_card (s.image M.col)).trans Finset.card_image_le)
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ s
  · exact Submodule.subset_span (by simpa using ⟨j, hj, rfl⟩)
  · rw [h j hj]
    exact Submodule.zero_mem _

end B0050
