module

public import B0122.Analysis.RotationPath
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0122

open B0077
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem star_mulVec_dotProduct_mulVec (M N : Matrix n n ℂ) (w : n → ℂ) :
    star (M *ᵥ w) ⬝ᵥ (N *ᵥ w) = star w ⬝ᵥ ((Mᴴ * N) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

omit [DecidableEq n] in
theorem re_star_dotProduct_self_nonneg (w : n → ℂ) : 0 ≤ (star w ⬝ᵥ w).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

theorem re_star_dotProduct_mulVec_le {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (w : n → ℂ) : (star w ⬝ᵥ (P *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
  have h := re_star_dotProduct_self_nonneg ((1 - P) *ᵥ w)
  rw [star_mulVec_dotProduct_mulVec, conjTranspose_sub, conjTranspose_one, hP.eq] at h
  have e : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h
  linarith

section Cube

variable {K : Matrix n n ℂ}

omit [DecidableEq n] in
theorem isHermitian_mul_self (hK : K.IsHermitian) : (K * K).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, hK.eq]

omit [DecidableEq n] in
theorem mul_self_mul_self_of_cube (hK3 : K * (K * K) = K) : K * K * (K * K) = K * K := by
  rw [Matrix.mul_assoc, hK3]

omit [DecidableEq n] in
theorem conjTranspose_rotationError (hK : K.IsHermitian) (c s : ℝ) :
    ((c : ℂ) • (K * K) - (Complex.I * (s : ℂ)) • K)ᴴ =
      (c : ℂ) • (K * K) + (Complex.I * (s : ℂ)) • K := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, hK.eq]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_smul,
    sub_neg_eq_add]

omit [DecidableEq n] in
theorem rotationError_conjTranspose_mul (hK3 : K * (K * K) = K) (c s : ℝ) :
    ((c : ℂ) • (K * K) + (Complex.I * (s : ℂ)) • K) *
        ((c : ℂ) • (K * K) - (Complex.I * (s : ℂ)) • K) =
      ((c ^ 2 + s ^ 2 : ℝ) : ℂ) • (K * K) := by
  have h1 := mul_self_mul_self_of_cube hK3
  have h2 : K * K * K = K := by rw [Matrix.mul_assoc, hK3]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h1,
    h2, hK3]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring_nf

omit [DecidableEq n] in
theorem rotationError_mul_conjTranspose (hK3 : K * (K * K) = K) (c s : ℝ) :
    ((c : ℂ) • (K * K) - (Complex.I * (s : ℂ)) • K) *
        ((c : ℂ) • (K * K) + (Complex.I * (s : ℂ)) • K) =
      ((c ^ 2 + s ^ 2 : ℝ) : ℂ) • (K * K) := by
  have h1 := mul_self_mul_self_of_cube hK3
  have h2 : K * K * K = K := by rw [Matrix.mul_assoc, hK3]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1,
    h2, hK3]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring_nf

theorem cos_sub_one_sq_add_sin_sq (x : ℝ) :
    (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 = 2 - 2 * Real.cos x := by
  nlinarith [Real.cos_sq_add_sin_sq x]

theorem cos_sub_one_sq_add_sin_sq_le (x : ℝ) :
    (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 ≤ x ^ 2 := by
  rw [cos_sub_one_sq_add_sin_sq]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem one_add_mul_one_add (E F : Matrix n n ℂ) : (1 + E) * (1 + F) = 1 + F + E + E * F := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
  abel

theorem unitary_one_add_rotationError (hK : K.IsHermitian) (hK3 : K * (K * K) = K) (x : ℝ) :
    (1 + ((((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K)))ᴴ *
        (1 + (((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K)) = 1 ∧
      (1 + (((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K)) *
        (1 + (((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K))ᴴ =
        1 := by
  have hs : (((Real.cos x - 1) ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) =
      -2 * ((Real.cos x - 1 : ℝ) : ℂ) := by
    rw [cos_sub_one_sq_add_sin_sq]
    push_cast
    ring
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_rotationError hK]
  constructor
  · rw [one_add_mul_one_add, rotationError_conjTranspose_mul hK3, hs]
    module
  · rw [one_add_mul_one_add, rotationError_mul_conjTranspose hK3, hs]
    module

theorem re_star_rotationError_le (hK : K.IsHermitian) (hK3 : K * (K * K) = K) (x : ℝ)
    (w : n → ℂ) :
    (star ((((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K) *ᵥ w) ⬝ᵥ
        ((((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K) *ᵥ w)).re ≤
      x ^ 2 * (star w ⬝ᵥ w).re := by
  rw [star_mulVec_dotProduct_mulVec, conjTranspose_rotationError hK,
    rotationError_conjTranspose_mul hK3, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  have h1 := re_star_dotProduct_mulVec_le (isHermitian_mul_self hK)
    (mul_self_mul_self_of_cube hK3) w
  have h2 := cos_sub_one_sq_add_sin_sq_le x
  have h3 := re_star_dotProduct_self_nonneg w
  have h4 : 0 ≤ (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 := by positivity
  calc ((Real.cos x - 1) ^ 2 + Real.sin x ^ 2) * (star w ⬝ᵥ ((K * K) *ᵥ w)).re
      ≤ ((Real.cos x - 1) ^ 2 + Real.sin x ^ 2) * (star w ⬝ᵥ w).re :=
        mul_le_mul_of_nonneg_left h1 h4
    _ ≤ x ^ 2 * (star w ⬝ᵥ w).re := mul_le_mul_of_nonneg_right h2 h3

theorem re_star_conjTranspose_rotationError_le (hK : K.IsHermitian) (hK3 : K * (K * K) = K)
    (x : ℝ) (w : n → ℂ) :
    (star ((((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K)ᴴ *ᵥ w) ⬝ᵥ
        ((((Real.cos x - 1 : ℝ) : ℂ) • (K * K) - (Complex.I * (Real.sin x : ℂ)) • K)ᴴ *ᵥ w)).re ≤
      x ^ 2 * (star w ⬝ᵥ w).re := by
  rw [star_mulVec_dotProduct_mulVec, conjTranspose_conjTranspose, conjTranspose_rotationError hK,
    rotationError_mul_conjTranspose hK3, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  have h1 := re_star_dotProduct_mulVec_le (isHermitian_mul_self hK)
    (mul_self_mul_self_of_cube hK3) w
  have h2 := cos_sub_one_sq_add_sin_sq_le x
  have h3 := re_star_dotProduct_self_nonneg w
  have h4 : 0 ≤ (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 := by positivity
  calc ((Real.cos x - 1) ^ 2 + Real.sin x ^ 2) * (star w ⬝ᵥ ((K * K) *ᵥ w)).re
      ≤ ((Real.cos x - 1) ^ 2 + Real.sin x ^ 2) * (star w ⬝ᵥ w).re :=
        mul_le_mul_of_nonneg_left h1 h4
    _ ≤ x ^ 2 * (star w ⬝ᵥ w).re := mul_le_mul_of_nonneg_right h2 h3

theorem norm_le_one_of_cube (hK : K.IsHermitian) (hK3 : K * (K * K) = K) : ‖K‖ ≤ 1 := by
  have hP : (K * K)ᴴ = K * K := (isHermitian_mul_self hK).eq
  have h1 : ‖K * K‖ = ‖K * K‖ * ‖K * K‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self (K * K), hP, Matrix.mul_assoc, hK3]
  have h2 : ‖K * K‖ = ‖K‖ * ‖K‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self K, hK.eq]
  have h0 := norm_nonneg (K * K)
  have h3 : ‖K * K‖ ≤ 1 := by nlinarith
  nlinarith [norm_nonneg K]

end Cube

section Rotation

variable {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)

include hu hv huv

omit hu hv huv in
theorem rotationPath_eq_one_add (θ t : ℝ) :
    rotationPath u v θ t = 1 + ((((Real.cos (t * θ) - 1 : ℝ) : ℂ) •
      (rotationGenerator u v * rotationGenerator u v) -
        (Complex.I * (Real.sin (t * θ) : ℂ)) • rotationGenerator u v)) := by
  rw [rotationPath, add_sub_assoc]

theorem unitary_rotationPath (θ t : ℝ) :
    (rotationPath u v θ t)ᴴ * rotationPath u v θ t = 1 ∧
      rotationPath u v θ t * (rotationPath u v θ t)ᴴ = 1 := by
  rw [rotationPath_eq_one_add]
  exact unitary_one_add_rotationError (isHermitian_rotationGenerator u v)
    (rotationGenerator_cube hu hv huv) _

theorem re_star_rotationPath_sub_le (θ t : ℝ) (w : n → ℂ) :
    (star ((rotationPath u v θ t - 1) *ᵥ w) ⬝ᵥ ((rotationPath u v θ t - 1) *ᵥ w)).re ≤
      (t * θ) ^ 2 * (star w ⬝ᵥ w).re := by
  rw [rotationPath_eq_one_add, add_sub_cancel_left]
  exact re_star_rotationError_le (isHermitian_rotationGenerator u v)
    (rotationGenerator_cube hu hv huv) _ w

theorem re_star_conjTranspose_rotationPath_sub_le (θ t : ℝ) (w : n → ℂ) :
    (star (((rotationPath u v θ t)ᴴ - 1) *ᵥ w) ⬝ᵥ (((rotationPath u v θ t)ᴴ - 1) *ᵥ w)).re ≤
      (t * θ) ^ 2 * (star w ⬝ᵥ w).re := by
  rw [rotationPath_eq_one_add, conjTranspose_add, conjTranspose_one,
    add_sub_cancel_left]
  exact re_star_conjTranspose_rotationError_le (isHermitian_rotationGenerator u v)
    (rotationGenerator_cube hu hv huv) _ w

theorem norm_rotationGenerator_le : ‖rotationGenerator u v‖ ≤ 1 :=
  norm_le_one_of_cube (isHermitian_rotationGenerator u v) (rotationGenerator_cube hu hv huv)

end Rotation

end B0122
