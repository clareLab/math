module

public import B0091.Integral.Determinant
public import B0091.Integral.Minor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0091

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
theorem one_le_det_one_add_transpose_mul_self (A : Matrix m n ℝ) : 1 ≤ (1 + Aᵀ * A).det := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact one_le_det_one_add (posSemidef_conjTranspose_mul_self A)

theorem log_det_one_add_sub_sub_le (A B C : Matrix m n ℝ) :
    Real.log (1 + (A - B - C)ᵀ * (A - B - C)).det ≤ 3 * Real.log (1 + Aᵀ * A).det +
      3 * Real.log (1 + Bᵀ * B).det + 3 * Real.log (1 + Cᵀ * C).det := by
  have h := det_one_add_sub_sub_le A B C
  simp only [conjTranspose_eq_transpose_of_trivial] at h
  have hA := one_le_det_one_add_transpose_mul_self A
  have hB := one_le_det_one_add_transpose_mul_self B
  have hC := one_le_det_one_add_transpose_mul_self C
  have hD := one_le_det_one_add_transpose_mul_self (A - B - C)
  calc Real.log (1 + (A - B - C)ᵀ * (A - B - C)).det
      ≤ Real.log ((1 + Aᵀ * A).det ^ 3 * (1 + Bᵀ * B).det ^ 3 * (1 + Cᵀ * C).det ^ 3) :=
        Real.log_le_log (by linarith) h
    _ = _ := by
        rw [Real.log_mul (mul_pos (pow_pos (by linarith) 3) (pow_pos (by linarith) 3)).ne'
          (pow_pos (by linarith) 3).ne', Real.log_mul (pow_pos (by linarith) 3).ne'
          (pow_pos (by linarith) 3).ne', Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast
        ring

theorem log_determinantalDivisor_le (T : Matrix m n ℤ) :
    Real.log (determinantalDivisor (rationalRank T) T : ℝ) ≤
      Real.log (1 + (T.map (Int.cast : ℤ → ℝ))ᵀ * T.map (Int.cast : ℤ → ℝ)).det / 2 := by
  obtain ⟨e, he⟩ := exists_embedding_det_ne_zero T
  set d := determinantalDivisor (rationalRank T) T
  have h1 : (1 : ℤ) ≤ d := one_le_determinantalDivisor T
  have hle : d ≤ |(T.submatrix e.1 e.2).det| :=
    Int.le_of_dvd (abs_pos.2 he) ((dvd_abs _ _).2 (determinantalDivisor_dvd _ T e))
  have hsq := sq_det_submatrix_le (T.map (Int.cast : ℤ → ℝ)) e.1.injective e.2.injective
  have hcast : ((T.map (Int.cast : ℤ → ℝ)).submatrix e.1 e.2).det =
      ((T.submatrix e.1 e.2).det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
  rw [hcast, conjTranspose_eq_transpose_of_trivial] at hsq
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have hle' : (d : ℝ) ≤ |((T.submatrix e.1 e.2).det : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hle
  have hd : (d : ℝ) ^ 2 ≤ ((T.submatrix e.1 e.2).det : ℝ) ^ 2 := by
    rw [← sq_abs ((T.submatrix e.1 e.2).det : ℝ)]
    exact pow_le_pow_left₀ (by linarith) hle' 2
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc Real.log d * 2 = Real.log ((d : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ _ := Real.log_le_log (pow_pos (by linarith) 2) (hd.trans hsq)

theorem height_sub_sub_le (A B C : Matrix m n ℤ) :
    Real.log (1 + ((A - B - C).map (Int.cast : ℤ → ℝ))ᵀ *
        (A - B - C).map (Int.cast : ℤ → ℝ)).det / 2 ≤
      3 * (Real.log (1 + (A.map (Int.cast : ℤ → ℝ))ᵀ * A.map (Int.cast : ℤ → ℝ)).det / 2) +
      3 * (Real.log (1 + (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)).det / 2) +
      3 * (Real.log (1 + (C.map (Int.cast : ℤ → ℝ))ᵀ * C.map (Int.cast : ℤ → ℝ)).det / 2) := by
  have e : (A - B - C).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) - B.map (Int.cast : ℤ → ℝ) - C.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp
  rw [e]
  have := log_det_one_add_sub_sub_le (A.map (Int.cast : ℤ → ℝ)) (B.map (Int.cast : ℤ → ℝ))
    (C.map (Int.cast : ℤ → ℝ))
  linarith

end B0091
