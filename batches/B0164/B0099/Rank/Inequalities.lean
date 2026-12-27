module

public import B0044.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace B0099

open Module

variable {F : Type*} [Field F]

theorem finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (S : Submodule F V) :
    finrank F (S.map f) + finrank F ↥(S ⊓ LinearMap.ker f) = finrank F S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 := Submodule.finrank_map_subtype_eq S ((LinearMap.ker f).comap S.subtype)
  rw [Submodule.map_comap_subtype] at h2
  omega

variable {ι : Type*} [Fintype ι]

theorem rank_mul_add_rank_mul_le {X M Y : Matrix ι ι F} (h : X * M * Y = 0) :
    (X * M).rank + (M * Y).rank ≤ M.rank := by
  have key := finrank_map_add_finrank_inf_ker X.mulVecLin (LinearMap.range M.mulVecLin)
  have h1 : (X * M).rank = finrank F ((LinearMap.range M.mulVecLin).map X.mulVecLin) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have h2 : (M * Y).rank ≤
      finrank F ↥(LinearMap.range M.mulVecLin ⊓ LinearMap.ker X.mulVecLin) := by
    rw [Matrix.rank]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    refine ⟨LinearMap.mem_range.mpr ⟨Y.mulVec v, ?_⟩, ?_⟩
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    · refine LinearMap.mem_ker.mpr ?_
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h, Matrix.zero_mulVec]
  have h3 : M.rank = finrank F (LinearMap.range M.mulVecLin) := rfl
  omega

theorem card_le_rank_of_lowerTriangular {τ γ : Type*} [Fintype τ] [LinearOrder γ]
    (M : Matrix ι ι F) (s c : τ → ι) (β : τ → γ) (hβ : Function.Injective β)
    (hd : ∀ t, M (s t) (c t) ≠ 0) (hl : ∀ t t', M (s t) (c t') ≠ 0 → β t' ≤ β t) :
    Fintype.card τ ≤ M.rank := by
  let _ : LinearOrder τ := LinearOrder.lift' β hβ
  have htri : (M.submatrix s c).IsLowerTriangular := by
    intro t t' htt
    have hlt : β t < β t' := OrderDual.toDual_lt_toDual.mp htt
    by_contra hne
    exact absurd (hl t t' hne) (not_le.mpr hlt)
  have hdet : (M.submatrix s c).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hd t
  rw [← Matrix.rank_of_det_ne_zero hdet]
  exact Matrix.rank_submatrix_le M s c

theorem rank_le_card_of_cols {κ : Type*} [Fintype κ] (M : Matrix ι ι F) (σ : κ → ι)
    (h : ∀ j, (∃ t, ∀ i, M i j = M i (σ t)) ∨ ∀ i, M i j = 0) :
    M.rank ≤ Fintype.card κ := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card (R := F) fun t => M.col (σ t))
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rcases h j with ⟨t, ht⟩ | h0
  · exact Submodule.subset_span ⟨t, funext fun i => (ht i).symm⟩
  · rw [show M.col j = 0 from funext h0]
    exact Submodule.zero_mem _

variable [DecidableEq ι]

variable (F) in
def coordinateProjection (a : ι → Bool) : Matrix ι ι F :=
  Matrix.diagonal fun i => if a i then 1 else 0

theorem coordinateProjection_mul_apply (a : ι → Bool) (M : Matrix ι ι F) (i j : ι) :
    (coordinateProjection F a * M) i j = if a i then M i j else 0 := by
  rw [coordinateProjection, Matrix.diagonal_mul]
  rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;> simp [ha]

theorem mul_coordinateProjection_apply (a : ι → Bool) (M : Matrix ι ι F) (i j : ι) :
    (M * coordinateProjection F a) i j = if a j then M i j else 0 := by
  rw [coordinateProjection, Matrix.mul_diagonal]
  rcases Bool.eq_false_or_eq_true (a j) with ha | ha <;> simp [ha]

theorem coordinateProjection_mul_mul_apply (a b : ι → Bool) (M : Matrix ι ι F) (i j : ι) :
    (coordinateProjection F a * M * coordinateProjection F b) i j =
      if a i = true ∧ b j = true then M i j else 0 := by
  rw [mul_coordinateProjection_apply, coordinateProjection_mul_apply]
  rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;> simp [ha, hb]

theorem coordinateProjection_mul_coordinateProjection (a b : ι → Bool) :
    coordinateProjection F a * coordinateProjection F b =
      coordinateProjection F fun i => a i && b i := by
  ext i j
  rw [coordinateProjection_mul_apply, coordinateProjection, coordinateProjection,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (b i) with hb | hb <;> simp [ha, hb]

theorem rank_projection_add_rank_projection_le (a b : ι → Bool) (M : Matrix ι ι F)
    (h : ∀ i j, a i = true → b j = false → M i j = 0) :
    (coordinateProjection F a * M * coordinateProjection F b).rank +
      (coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j).rank ≤
        M.rank := by
  have e1 : coordinateProjection F a * M =
      coordinateProjection F a * M * coordinateProjection F b := by
    ext i j
    rw [coordinateProjection_mul_mul_apply, coordinateProjection_mul_apply]
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;> simp [ha, hb, h i j]
  have e2 : M * coordinateProjection F (fun j => !b j) =
      coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j := by
    ext i j
    rw [coordinateProjection_mul_mul_apply, mul_coordinateProjection_apply]
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;> simp [ha, hb, h i j]
  have e3 : coordinateProjection F a * M * coordinateProjection F (fun j => !b j) = 0 := by
    ext i j
    rw [coordinateProjection_mul_mul_apply, Matrix.zero_apply]
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;> simp [ha, hb, h i j]
  have := rank_mul_add_rank_mul_le e3
  rwa [e2, e1] at this

theorem rank_le_rank_projection_add_rank_projection (a b : ι → Bool) (M : Matrix ι ι F)
    (h1 : ∀ i j, a i = true → b j = false → M i j = 0)
    (h2 : ∀ i j, a i = false → b j = true → M i j = 0) :
    M.rank ≤ (coordinateProjection F a * M * coordinateProjection F b).rank +
      (coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j).rank := by
  have e : M = coordinateProjection F a * M * coordinateProjection F b +
      coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j := by
    ext i j
    rw [Matrix.add_apply, coordinateProjection_mul_mul_apply, coordinateProjection_mul_mul_apply]
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b j) with hb | hb <;> simp [ha, hb, h1 i j, h2 i j]
  conv_lhs => rw [e]
  exact B0044.rank_add_le _ _

theorem rank_neg (M : Matrix ι ι F) : (-M).rank = M.rank := by
  simpa using (B0044.rank_sub_comm M 0).symm

theorem pow_sub_pow_eq_sum (X Y : Matrix ι ι F) (m : ℕ) :
    X ^ m - Y ^ m = ∑ j ∈ Finset.range m, Y ^ (m - 1 - j) * (X - Y) * X ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ j ∈ Finset.range m, Y ^ (m + 1 - 1 - j) * (X - Y) * X ^ j =
        Y * (Y ^ (m - 1 - j) * (X - Y) * X ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show m - 1 - j + 1 = m + 1 - 1 - j by omega]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl e, ← Finset.mul_sum, ← ih,
      show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, pow_succ' X m, pow_succ' Y m, mul_sub,
      sub_mul]
    abel

end B0099
