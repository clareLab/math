module

public import B0191.Hyperlinear.Cheeger

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {σ ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq σ] in
theorem trace_conjTranspose_mul_self (A : Matrix σ κ ℂ) :
    (Aᴴ * A).trace = (hilbertSchmidtSq A : ℂ) := by
  rw [hilbertSchmidtSq_eq_sum_columns]
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, euclideanSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

omit [DecidableEq σ] in
theorem hilbertSchmidtSq_zero : hilbertSchmidtSq (0 : Matrix σ κ ℂ) = 0 := by
  simp [hilbertSchmidtSq]

omit [DecidableEq σ] in
theorem hilbertSchmidtSq_eq_zero {A : Matrix σ κ ℂ} (h : hilbertSchmidtSq A = 0) : A = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)).mp h
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (A i j)).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

omit [DecidableEq σ] in
theorem hilbertSchmidtSq_smul (z : ℂ) (A : Matrix σ κ ℂ) :
    hilbertSchmidtSq (z • A) = Complex.normSq z * hilbertSchmidtSq A := by
  simp only [hilbertSchmidtSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

omit [DecidableEq σ] in
theorem hilbertSchmidtSq_add (P Q : Matrix σ κ ℂ) :
    hilbertSchmidtSq (P + Q) = hilbertSchmidtSq P + hilbertSchmidtSq Q +
      2 * (Qᴴ * P).trace.re := by
  have h : (Pᴴ * Q).trace = star (Qᴴ * P).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hilbertSchmidtSq_eq_trace, hilbertSchmidtSq_eq_trace, hilbertSchmidtSq_eq_trace,
    conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, h]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

omit [DecidableEq σ] in
theorem hilbertSchmidtSq_add_le (P Q : Matrix σ κ ℂ) :
    hilbertSchmidtSq (P + Q) ≤ 2 * hilbertSchmidtSq P + 2 * hilbertSchmidtSq Q := by
  have h := hilbertSchmidtNorm_add_le P Q
  have h0 := hilbertSchmidtNorm_nonneg (P + Q)
  rw [← hilbertSchmidtNorm_sq, ← hilbertSchmidtNorm_sq, ← hilbertSchmidtNorm_sq]
  nlinarith [sq_nonneg (hilbertSchmidtNorm P - hilbertSchmidtNorm Q),
    hilbertSchmidtNorm_nonneg P, hilbertSchmidtNorm_nonneg Q]

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]

omit [Fintype σ] [DecidableEq σ] in
theorem euclideanSq_column (X : Matrix κ σ ℂ) (i : σ) :
    euclideanSq (fun k => X k i) = ((Xᴴ * X) i i).re := by
  rw [euclideanSq_eq]
  simp [dotProduct, Matrix.mul_apply]

end B0191.Spectral
