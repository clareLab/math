module

public import B0034.Matrix.Schur
public import B0034.Basic.Monomial

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

variable {K : Type*} [Field K] {n : ℕ}

theorem isUnit_submatrix_perm (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A)
    (σ : Equiv.Perm (Fin n)) : IsUnit (A.submatrix id σ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permute', isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem logb_minorCount_sub_nonneg (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    0 ≤ Real.logb 2 (minorCount A) - n := by
  have h := (vecTwoBases A hA).s_nonneg
  unfold TwoBases.s at h
  rwa [vecTwoBases_numBases] at h

theorem exists_monomial_of_isUnit (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃ P, IsMonomial P ∧ ((A - P).rank : ℝ) ≤ 1560 * (Real.logb 2 (minorCount A) - n) := by
  obtain ⟨σ, hσ⟩ := exists_perm_cutRank_le A hA
  have hs := logb_minorCount_sub_nonneg A hA
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊312 * (Real.logb 2 (minorCount A) - n)⌋₊ := ⟨_, rfl⟩
  have hcut : CutRankLE (A.submatrix id σ) k := fun I => by
    rw [hk]
    exact Nat.le_floor (hσ I)
  obtain ⟨w, hw, hrank⟩ := exists_diagonal_rank_sub_le (A.submatrix id σ)
    (isUnit_submatrix_perm A hA σ) hcut
  refine ⟨(Matrix.diagonal w).submatrix id σ.symm, isMonomial_diagonal_submatrix w hw σ, ?_⟩
  have heq : (A - (Matrix.diagonal w).submatrix id σ.symm).submatrix id σ =
      A.submatrix id σ - Matrix.diagonal w := by
    ext i j
    simp
  have hr : (A - (Matrix.diagonal w).submatrix id σ.symm).rank =
      (A.submatrix id σ - Matrix.diagonal w).rank := by
    rw [← heq]
    exact (Matrix.rank_submatrix _ (Equiv.refl _) σ).symm
  rw [hr]
  have hfloor : (k : ℝ) ≤ 312 * (Real.logb 2 (minorCount A) - n) := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg (by norm_num) hs)
  have hcast : ((A.submatrix id σ - Matrix.diagonal w).rank : ℝ) ≤ 5 * k := by
    exact_mod_cast hrank
  linarith

theorem rank_le_block_add (Y : Matrix (Fin n) (Fin n) K) (R S : Finset (Fin n)) :
    Y.rank ≤ (Y.submatrix ((↑) : R → Fin n) ((↑) : S → Fin n)).rank + Rᶜ.card + Sᶜ.card := by
  have h1 := rank_le_rows Y R
  have h2 := rank_le_cols (Y.submatrix ((↑) : R → Fin n) id) S
  have h3 := Matrix.rank_le_card_height (Y.submatrix ((↑) : ↥Rᶜ → Fin n) id)
  have h4 := Matrix.rank_le_card_width
    ((Y.submatrix ((↑) : R → Fin n) id).submatrix id ((↑) : ↥Sᶜ → Fin n))
  rw [Fintype.card_coe] at h3 h4
  have h5 : (Y.submatrix ((↑) : R → Fin n) id).submatrix id ((↑) : S → Fin n) =
      Y.submatrix ((↑) : R → Fin n) ((↑) : S → Fin n) := rfl
  rw [h5] at h2
  omega

theorem exists_square_unit (A : Matrix (Fin n) (Fin n) K) :
    ∃ (R S : Finset (Fin n)) (hR : R.card = A.rank) (hS : S.card = A.rank),
      IsUnit (A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS)) := by
  obtain ⟨R, S, -, -, hRcard, hSR, hmin⟩ := exists_minor_ne_zero A univ univ
  have hrk : (A.submatrix ((↑) : ↥(univ : Finset (Fin n)) → Fin n)
      ((↑) : ↥(univ : Finset (Fin n)) → Fin n)).rank = A.rank := by
    have : A.submatrix ((↑) : ↥(univ : Finset (Fin n)) → Fin n)
        ((↑) : ↥(univ : Finset (Fin n)) → Fin n) =
        A.submatrix (Equiv.subtypeUnivEquiv mem_univ) (Equiv.subtypeUnivEquiv mem_univ) := rfl
    rw [this, Matrix.rank_submatrix]
  have hR : R.card = A.rank := hRcard.trans hrk
  have hS : S.card = A.rank := hSR.trans hR
  refine ⟨R, S, hR, hS, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← minor_eq_det A hR hS]
  exact isUnit_iff_ne_zero.mpr hmin

theorem two_pow_rank_le_minorCount (A : Matrix (Fin n) (Fin n) K) :
    2 ^ A.rank ≤ minorCount A := by
  obtain ⟨R, S, hR, hS, hG⟩ := exists_square_unit A
  have h1 := (vecTwoBases _ hG).two_pow_le_numBases
  rw [vecTwoBases_numBases] at h1
  exact h1.trans (minorCount_submatrix_le A _ _)

theorem exists_monomial_rank_sub_le (A : Matrix (Fin n) (Fin n) K) : ∃ P, IsMonomial P ∧
    ((A - P).rank : ℝ) ≤
      1560 * (Real.logb 2 (minorCount A) - A.rank) + 2 * ((n : ℝ) - A.rank) := by
  obtain ⟨R, S, hR, hS, hG⟩ := exists_square_unit A
  obtain ⟨P₀, hP₀, hrank₀⟩ := exists_monomial_of_isUnit _ hG
  obtain ⟨P, hP, hsub⟩ := exists_isMonomial_extend R S hR hS P₀ hP₀
  refine ⟨P, hP, ?_⟩
  have hm : (minorCount (A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS)) : ℝ) ≤
      minorCount A := by
    exact_mod_cast minorCount_submatrix_le A _ _
  have hlog : Real.logb 2 (minorCount (A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS))) ≤
      Real.logb 2 (minorCount A) :=
    Real.logb_le_logb_of_le one_lt_two (minorCount_pos _) hm
  have hsubeq : (A - P).submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS) =
      A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS) - P₀ := hsub ▸ rfl
  have hblock := rank_le_block_add (A - P) R S
  have h1 : ((A - P).submatrix ((↑) : R → Fin n) ((↑) : S → Fin n)).rank =
      (A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS) - P₀).rank := by
    rw [← rank_submatrix_orderEmbOfFin (A - P) R S hR hS, hsubeq]
  rw [h1, card_compl, card_compl, Fintype.card_fin, hR, hS] at hblock
  have hrn : A.rank ≤ n := (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin n)
  have h2 : ((A - P).rank : ℝ) ≤
      (A.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS) - P₀).rank +
        ((n - A.rank : ℕ) : ℝ) + ((n - A.rank : ℕ) : ℝ) := by
    exact_mod_cast hblock
  rw [Nat.cast_sub hrn] at h2
  linarith

end B0034
