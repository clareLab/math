module

public import B0077.Determinant.Unitary
public import B0077.Spectral.Hellinger

@[expose] public section

namespace B0077

open Finset Matrix ComplexConjugate
open scoped ComplexOrder

theorem sum_blockDiagonal_submatrix {m o p R : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    [Fintype p] [AddCommMonoid R] (F : ℂ → ℂ → R) (hF : F 0 0 = 0) (A B : o → Matrix m m ℂ)
    (e : p ≃ m × o) :
    ∑ y, ∑ x, F ((blockDiagonal A).submatrix e e y x) ((blockDiagonal B).submatrix e e y x) =
      ∑ k, ∑ i, ∑ j, F (A k i j) (B k i j) := by
  have h1 : ∀ y, ∑ x, F (blockDiagonal A (e y) (e x)) (blockDiagonal B (e y) (e x)) =
      ∑ b, F (blockDiagonal A (e y) b) (blockDiagonal B (e y) b) :=
    fun y => Fintype.sum_equiv e _ _ fun x => rfl
  simp only [submatrix_apply, h1]
  rw [Fintype.sum_equiv e _ (fun a => ∑ b, F (blockDiagonal A a b) (blockDiagonal B a b))
    fun y => rfl, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [blockDiagonal_apply]
  · intro k' _ hk'
    simp [blockDiagonal_apply, Ne.symm hk', hF]
  · simp

theorem sum_norm_sq_of_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) : ∑ i, ∑ j, ‖U i j‖ ^ 2 = Fintype.card m := by
  rw [Finset.sum_comm]
  simp [sum_norm_sq_of_conjTranspose_mul_eq_one hU]

section Blocks

variable {r K : ℕ}

theorem blockOperator_eq_zero {c : Fin K → Fin r → Fin r → Fin 2} (h : meanSquare c = 0) :
    blockOperator c = 0 := by
  have h1 := blockOperator_mul_self c
  rw [h, Complex.ofReal_zero, zero_smul] at h1
  have h2 : (blockOperator c)ᴴ * blockOperator c = 0 := by
    rw [(isHermitian_blockOperator c).eq]
    exact h1
  exact conjTranspose_mul_self_eq_zero.mp h2

theorem blockOperator_eq_smul_blockUnitary {c : Fin K → Fin r → Fin r → Fin 2}
    (h : meanSquare c ≠ 0) :
    blockOperator c = ((Real.sqrt (meanSquare c) : ℝ) : ℂ) • blockUnitary c := by
  have hpos : 0 < Real.sqrt (meanSquare c) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (meanSquare_nonneg c) (Ne.symm h))
  rw [blockUnitary, ite_eq_right h, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hpos.ne',
    Complex.ofReal_one, one_smul]

noncomputable def approximationDefect (s : ℝ) : ℝ := (1 - Real.sqrt s * (3 - s) / 2) ^ 2

theorem sum_norm_sq_blockUnitary_sub (c : Fin K → Fin r → Fin r → Fin 2) :
    ∑ i, ∑ j, ‖blockUnitary c i j -
      ((((3 - meanSquare c) / 2 : ℝ) : ℂ) • blockOperator c) i j‖ ^ 2 =
      2 ^ K * approximationDefect (meanSquare c) := by
  have hcard : (Fintype.card (Fin K → Fin 2) : ℝ) = 2 ^ K := by simp
  by_cases h : meanSquare c = 0
  · rw [blockOperator_eq_zero h, blockUnitary, ite_eq_left h, approximationDefect, h]
    simp only [smul_zero, Matrix.zero_apply, sub_zero, Real.sqrt_zero, zero_mul, zero_div,
      sub_zero, one_pow, mul_one]
    rw [sum_norm_sq_of_conjTranspose_mul_self (by simp), hcard]
  · set t : ℝ := 1 - Real.sqrt (meanSquare c) * (3 - meanSquare c) / 2
    have e : ∀ i j, blockUnitary c i j -
        ((((3 - meanSquare c) / 2 : ℝ) : ℂ) • blockOperator c) i j =
          (t : ℂ) * blockUnitary c i j := by
      intro i j
      rw [blockOperator_eq_smul_blockUnitary h, smul_smul, Matrix.smul_apply, smul_eq_mul]
      simp only [t]
      push_cast
      ring
    simp only [e, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sum_norm_sq_of_conjTranspose_mul_self (conjTranspose_blockUnitary_mul c), hcard,
      approximationDefect]
    ring

theorem sum_star_mul_eq_trace {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ∑ i, ∑ j, star (A i j) * B i j = (Aᴴ * B).trace := by
  rw [Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply]

theorem sum_star_blockOperator_mul_blockUnitary (c : Fin K → Fin r → Fin r → Fin 2) :
    ∑ i, ∑ j, star (blockOperator c i j) * blockUnitary c i j =
      ((Real.sqrt (meanSquare c) * 2 ^ K : ℝ) : ℂ) := by
  have hcard : ((Fintype.card (Fin K → Fin 2) : ℕ) : ℂ) = 2 ^ K := by simp
  by_cases h : meanSquare c = 0
  · simp [blockOperator_eq_zero h, h]
  · rw [sum_star_mul_eq_trace, (isHermitian_blockOperator c).eq]
    have hpos : 0 < Real.sqrt (meanSquare c) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (meanSquare_nonneg c) (Ne.symm h))
    have hU : blockOperator c * blockUnitary c =
        ((Real.sqrt (meanSquare c) : ℝ) : ℂ) • (1 : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℂ) := by
      rw [blockUnitary, ite_eq_right h, Matrix.mul_smul, blockOperator_mul_self, smul_smul,
        ← Complex.ofReal_mul]
      congr 2
      rw [one_div, inv_mul_eq_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (meanSquare_nonneg c)]
    rw [hU, trace_smul, trace_one, smul_eq_mul, hcard]
    push_cast
    ring

theorem sum_norm_sq_blockOperator (c : Fin K → Fin r → Fin r → Fin 2) :
    ∑ i, ∑ j, ‖blockOperator c i j‖ ^ 2 = meanSquare c * 2 ^ K := by
  have h := sum_star_mul_eq_trace (blockOperator c) (blockOperator c)
  rw [(isHermitian_blockOperator c).eq, blockOperator_mul_self, trace_smul, trace_one,
    smul_eq_mul] at h
  simp only [Complex.star_def, Complex.conj_mul'] at h
  have h' : ((∑ i, ∑ j, ‖blockOperator c i j‖ ^ 2 : ℝ) : ℂ) = ((meanSquare c * 2 ^ K : ℝ) : ℂ) := by
    push_cast at h ⊢
    rw [h]
    simp
  exact_mod_cast h'

end Blocks

section FrobeniusDistance

variable {r K n : ℕ}

theorem frobeniusNorm_sq_determinantUnitary_sub (hn : K * (r * r) + K = n) :
    frobeniusNorm (determinantUnitary hn - determinantApproximant hn) ^ 2 =
      2 ^ K * ∑ c : Fin K → Fin r → Fin r → Fin 2, approximationDefect (meanSquare c) := by
  rw [frobeniusNorm_sq, Finset.mul_sum]
  simp only [Matrix.sub_apply]
  rw [determinantUnitary, determinantApproximant,
    sum_blockDiagonal_submatrix (fun a b => ‖a - b‖ ^ 2) (by simp)]
  exact Finset.sum_congr rfl fun c _ => sum_norm_sq_blockUnitary_sub c

theorem sum_star_determinantOperator_mul (hn : K * (r * r) + K = n) :
    ∑ y, ∑ x, star (determinantOperator hn y x) * determinantUnitary hn y x =
      ((2 ^ K * ∑ c : Fin K → Fin r → Fin r → Fin 2, Real.sqrt (meanSquare c) : ℝ) : ℂ) := by
  rw [determinantOperator, determinantUnitary,
    sum_blockDiagonal_submatrix (fun a b => star a * b) (by simp)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_star_blockOperator_mul_blockUnitary]
  push_cast
  ring

theorem frobeniusNorm_sq_determinantOperator (hn : K * (r * r) + K = n) :
    frobeniusNorm (determinantOperator hn) ^ 2 =
      2 ^ K * ∑ c : Fin K → Fin r → Fin r → Fin 2, meanSquare c := by
  rw [frobeniusNorm_sq, Finset.mul_sum]
  have h := sum_blockDiagonal_submatrix (fun a _ => ‖a‖ ^ 2) (by simp)
    (fun c => blockOperator (r := r) c) (fun c => blockOperator c) (configurationEquiv hn)
  rw [determinantOperator, h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_norm_sq_blockOperator]
  ring

end FrobeniusDistance

end B0077
