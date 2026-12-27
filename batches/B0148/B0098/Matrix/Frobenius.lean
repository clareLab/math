module

public import B0098.Matrix.Functional
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace B0098

open Matrix
open scoped ComplexOrder

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

section Positive

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

theorem re_trace_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  simpa using (Complex.le_def.mp hA.trace_nonneg).1

theorem trace_eq_ofReal {A : Matrix κ κ ℂ} (hA : A.PosSemidef) :
    A.trace = ((A.trace.re : ℝ) : ℂ) := by
  have h := (Complex.le_def.mp hA.trace_nonneg).2
  exact Complex.ext (by simp) (by simpa using h.symm)

omit [Fintype μ] in
theorem posSemidef_sub_congr {A B : Matrix κ κ ℂ} (h : (B - A).PosSemidef) (C : Matrix μ κ ℂ) :
    (C * B * Cᴴ - C * A * Cᴴ).PosSemidef := by
  have h1 := h.mul_mul_conjTranspose_same C
  rwa [Matrix.mul_sub, Matrix.sub_mul] at h1

theorem eq_zero_of_posSemidef_of_neg {A : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (hA' : (-A).PosSemidef) : A = 0 := by
  have h1 := hA'.trace_nonneg
  rw [trace_neg, neg_nonneg] at h1
  exact hA.trace_eq_zero_iff.mp (le_antisymm h1 hA.trace_nonneg)

theorem re_trace_le_of_posSemidef_sub {A B : Matrix κ κ ℂ} (h : (B - A).PosSemidef) :
    A.trace.re ≤ B.trace.re := by
  have h1 := re_trace_nonneg h
  rw [trace_sub, Complex.sub_re] at h1
  linarith

end Positive

section Frobenius

variable {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]

noncomputable def frobeniusNorm (M : Matrix κ μ ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)

open scoped Matrix.Norms.Frobenius in
theorem frobeniusNorm_eq_norm (M : Matrix κ μ ℂ) : frobeniusNorm M = ‖M‖ := by
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem frobeniusNorm_nonneg (M : Matrix κ μ ℂ) : 0 ≤ frobeniusNorm M := Real.sqrt_nonneg _

theorem frobeniusNorm_sq (M : Matrix κ μ ℂ) :
    frobeniusNorm M ^ 2 = ∑ x, ∑ y, ‖M x y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
theorem frobeniusNorm_add_le (X Y : Matrix κ μ ℂ) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_add_le X Y

open scoped Matrix.Norms.Frobenius in
theorem frobeniusNorm_neg (X : Matrix κ μ ℂ) : frobeniusNorm (-X) = frobeniusNorm X := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_neg X

theorem frobeniusNorm_conjTranspose (M : Matrix κ μ ℂ) : frobeniusNorm Mᴴ = frobeniusNorm M := by
  rw [frobeniusNorm, frobeniusNorm, Finset.sum_comm]
  simp

theorem frobeniusNorm_sq_eq_re_trace (M : Matrix κ μ ℂ) :
    frobeniusNorm M ^ 2 = (Mᴴ * M).trace.re := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul_self_eq, Complex.ofReal_re]

theorem frobeniusNorm_sq_eq_re_trace' (M : Matrix κ μ ℂ) :
    frobeniusNorm M ^ 2 = (M * Mᴴ).trace.re := by
  rw [← frobeniusNorm_conjTranspose, frobeniusNorm_sq_eq_re_trace, conjTranspose_conjTranspose]

theorem norm_trace_mul_le (Y : Matrix κ μ ℂ) (Z : Matrix μ κ ℂ) :
    ‖(Y * Z).trace‖ ≤ frobeniusNorm Y * frobeniusNorm Z := by
  have h1 : ‖(Y * Z).trace‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * ‖Z j i‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  have h2 : (∑ i, ∑ j, ‖Y i j‖ * ‖Z j i‖) ^ 2 ≤
      (∑ i, ∑ j, ‖Y i j‖ ^ 2) * ∑ i, ∑ j, ‖Z j i‖ ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, ∑ j, ‖Z j i‖ ^ 2 = ∑ j, ∑ i, ‖Z j i‖ ^ 2 := Finset.sum_comm
  rw [frobeniusNorm, frobeniusNorm, ← Real.sqrt_mul
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ← h3]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

theorem frobeniusNorm_le_of_sq_le {X : Matrix κ μ ℂ} {Y : Matrix ν μ ℂ}
    (h : frobeniusNorm X ^ 2 ≤ frobeniusNorm Y ^ 2) : frobeniusNorm X ≤ frobeniusNorm Y := by
  nlinarith [frobeniusNorm_nonneg X, frobeniusNorm_nonneg Y]

theorem frobeniusNorm_mul_le_left [DecidableEq κ] {C : Matrix ν κ ℂ}
    (h : (1 - Cᴴ * C).PosSemidef) (X : Matrix κ μ ℂ) : frobeniusNorm (C * X) ≤ frobeniusNorm X := by
  have h1 := re_trace_nonneg (h.conjTranspose_mul_mul_same X)
  have e : Xᴴ * (1 - Cᴴ * C) * X = Xᴴ * X - (C * X)ᴴ * (C * X) := by
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e, trace_sub, Complex.sub_re] at h1
  apply frobeniusNorm_le_of_sq_le
  rw [frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace]
  linarith

theorem frobeniusNorm_mul_le_right [DecidableEq μ] {C : Matrix μ ν ℂ}
    (h : (1 - C * Cᴴ).PosSemidef) (X : Matrix κ μ ℂ) : frobeniusNorm (X * C) ≤ frobeniusNorm X := by
  rw [← frobeniusNorm_conjTranspose, conjTranspose_mul, ← frobeniusNorm_conjTranspose X]
  refine frobeniusNorm_mul_le_left ?_ _
  rwa [conjTranspose_conjTranspose]

theorem posSemidef_one_sub_mul [DecidableEq κ] {A B : Matrix κ κ ℂ} (hA : (1 - Aᴴ * A).PosSemidef)
    (hB : (1 - Bᴴ * B).PosSemidef) : (1 - (A * B)ᴴ * (A * B)).PosSemidef := by
  have h := hB.add (hA.conjTranspose_mul_mul_same B)
  convert h using 1
  rw [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel

end Frobenius

end B0098
