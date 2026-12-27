module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Algebra.BigOperators.Fin
public import B0077.Statements.Main

@[expose] public section

namespace B0077

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {j : ℕ}

noncomputable def orthogonalComplementProjection (Y : Matrix (Fin j) κ ℝ) : Matrix κ κ ℝ :=
  1 - Yᵀ * (Y * Yᵀ)⁻¹ * Y

theorem transpose_orthogonalComplementProjection (Y : Matrix (Fin j) κ ℝ) :
    (orthogonalComplementProjection Y)ᵀ = orthogonalComplementProjection Y := by
  rw [orthogonalComplementProjection, transpose_sub, transpose_one, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

theorem orthogonalComplementProjection_mul_self {Y : Matrix (Fin j) κ ℝ}
    (h : (Y * Yᵀ).det ≠ 0) :
    orthogonalComplementProjection Y * orthogonalComplementProjection Y =
      orthogonalComplementProjection Y := by
  have hG : (Y * Yᵀ)⁻¹ * (Y * Yᵀ) = 1 := nonsing_inv_mul _ (Ne.isUnit h)
  have hQ : Yᵀ * (Y * Yᵀ)⁻¹ * Y * (Yᵀ * (Y * Yᵀ)⁻¹ * Y) = Yᵀ * (Y * Yᵀ)⁻¹ * Y := by
    calc Yᵀ * (Y * Yᵀ)⁻¹ * Y * (Yᵀ * (Y * Yᵀ)⁻¹ * Y)
        = Yᵀ * ((Y * Yᵀ)⁻¹ * (Y * Yᵀ)) * (Y * Yᵀ)⁻¹ * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hG, Matrix.mul_one]
  simp only [orthogonalComplementProjection, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    hQ]
  abel

theorem trace_orthogonalComplementProjection {Y : Matrix (Fin j) κ ℝ} (h : (Y * Yᵀ).det ≠ 0) :
    (orthogonalComplementProjection Y).trace = Fintype.card κ - j := by
  have hG : (Y * Yᵀ)⁻¹ * (Y * Yᵀ) = 1 := nonsing_inv_mul _ (Ne.isUnit h)
  rw [orthogonalComplementProjection, trace_sub, trace_one, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, hG, trace_one, Fintype.card_fin]

theorem det_mul_transpose_succ (X : Matrix (Fin (j + 1)) κ ℝ)
    (h : (X.submatrix Fin.castSucc id * (X.submatrix Fin.castSucc id)ᵀ).det ≠ 0) :
    (X * Xᵀ).det = (X.submatrix Fin.castSucc id * (X.submatrix Fin.castSucc id)ᵀ).det *
      (X (Fin.last j) ⬝ᵥ
        (orthogonalComplementProjection (X.submatrix Fin.castSucc id) *ᵥ X (Fin.last j))) := by
  set Y := X.submatrix Fin.castSucc id
  set x := X (Fin.last j)
  have hblock : (X * Xᵀ).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (Y * Yᵀ) (Y * (replicateRow (Fin 1) x)ᵀ) (replicateRow (Fin 1) x * Yᵀ)
        (replicateRow (Fin 1) x * (replicateRow (Fin 1) x)ᵀ) := by
    ext (a | a) (b | b)
    · rfl
    · fin_cases b
      rfl
    · fin_cases a
      rfl
    · fin_cases a
      fin_cases b
      rfl
  have := (Y * Yᵀ).invertibleOfIsUnitDet (Ne.isUnit h)
  rw [← det_submatrix_equiv_self finSumFinEquiv (X * Xᵀ), hblock, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv]
  congr 1
  have e : replicateRow (Fin 1) x * Yᵀ * (Y * Yᵀ)⁻¹ * (Y * (replicateRow (Fin 1) x)ᵀ) =
      replicateRow (Fin 1) x * (Yᵀ * (Y * Yᵀ)⁻¹ * Y) * (replicateRow (Fin 1) x)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [det_fin_one, Matrix.sub_apply, e, orthogonalComplementProjection, sub_mulVec, one_mulVec,
    dotProduct_sub]
  congr 1
  generalize Yᵀ * (Y * Yᵀ)⁻¹ * Y = Q
  simp only [Matrix.mul_apply, replicateRow_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
theorem det_mul_transpose_eq_zero (X : Matrix (Fin (j + 1)) κ ℝ)
    (h : (X.submatrix Fin.castSucc id * (X.submatrix Fin.castSucc id)ᵀ).det = 0) :
    (X * Xᵀ).det = 0 := by
  set Y := X.submatrix Fin.castSucc id
  obtain ⟨v, hv, hYv⟩ := exists_mulVec_eq_zero_iff.mpr h
  have e1 : v ⬝ᵥ ((Y * Yᵀ) *ᵥ v) = (Yᵀ *ᵥ v) ⬝ᵥ (Yᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hYv, dotProduct_zero] at e1
  have hYt : Yᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp e1.symm
  have hw : (Fin.snoc v 0 : Fin (j + 1) → ℝ) ≠ 0 := by
    intro h0
    apply hv
    funext i
    have := congrFun h0 (Fin.castSucc i)
    simpa using this
  have hXw : Xᵀ *ᵥ (Fin.snoc v 0 : Fin (j + 1) → ℝ) = 0 := by
    funext k
    have hk := congrFun hYt k
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hk ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    exact hk
  exact exists_mulVec_eq_zero_iff.mp ⟨_, hw, by rw [← mulVec_mulVec, hXw, mulVec_zero]⟩

end B0077
