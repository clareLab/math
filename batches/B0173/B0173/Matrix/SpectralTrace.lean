module

public import B0173.Matrix.ExtremeEigenvalues

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

theorem unitary_mul_conjTranspose (U : Matrix.unitaryGroup m ℂ) :
    (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self U

theorem conjTranspose_mul_unitary (U : Matrix.unitaryGroup m ℂ) :
    (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self U

theorem conj_diagonal_pow (U : Matrix m m ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (d : m → ℂ) (r : ℕ) : (U * diagonal d * Uᴴ) ^ r = U * diagonal (d ^ r) * Uᴴ := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : diagonal (1 : m → ℂ) = 1 := diagonal_one
    rw [h1, mul_one, hU']
  | succ r ih =>
    rw [pow_succ, ih, pow_succ]
    have h1 : diagonal (d ^ r * d) = diagonal (d ^ r) * diagonal d :=
      (diagonal_mul_diagonal _ _).symm
    rw [h1]
    simp only [mul_assoc]
    rw [← mul_assoc Uᴴ U, hU, one_mul]

theorem pow_eq_diagonal {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℕ) :
    A ^ r = (hA.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ) ^ r) *
        (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  conv_lhs => rw [eq_diagonal_eigenvalues hA]
  rw [conj_diagonal_pow _ (conjTranspose_mul_unitary _) (unitary_mul_conjTranspose _)]
  rfl

def spectralOverlap {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (Y : Matrix m m ℂ) (k l : m) : ℝ :=
  ‖((hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ * Y * (hB.eigenvectorUnitary : Matrix m m ℂ)) k l‖ ^ 2

theorem spectralOverlap_nonneg {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (Y : Matrix m m ℂ) (k l : m) : 0 ≤ spectralOverlap hA hB Y k l := by
  unfold spectralOverlap
  positivity

theorem trace_mul_diagonal_mul_diagonal (P Q : Matrix m m ℂ) (d e : m → ℂ) :
    trace (P * diagonal d * Q * diagonal e) = ∑ k, ∑ l, P l k * d k * Q k l * e l := by
  rw [trace, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal]

theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem trace_conj_diagonal_mul (Y U V : Matrix m m ℂ) (d e : m → ℂ) :
    trace (Y * (U * diagonal d * Uᴴ) * Y * (V * diagonal e * Vᴴ)) =
      ∑ k, ∑ l, (Vᴴ * Y * U) l k * d k * (Uᴴ * Y * V) k l * e l := by
  have e1 : Y * (U * diagonal d * Uᴴ) * Y * (V * diagonal e * Vᴴ) =
      (Y * (U * diagonal d * Uᴴ) * Y * (V * diagonal e)) * Vᴴ := by
    simp only [mul_assoc]
  have e2 : Vᴴ * (Y * (U * diagonal d * Uᴴ) * Y * (V * diagonal e)) =
      (Vᴴ * Y * U) * diagonal d * (Uᴴ * Y * V) * diagonal e := by
    simp only [mul_assoc]
  rw [e1, trace_mul_comm, e2, trace_mul_diagonal_mul_diagonal]

theorem trace_mul_pow_mul_pow {A B Y : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hY : Y.IsHermitian) (r t : ℕ) :
    trace (Y * A ^ r * Y * B ^ t) =
      ((∑ k, ∑ l, spectralOverlap hA hB Y k l * hA.eigenvalues k ^ r *
        hB.eigenvalues l ^ t : ℝ) : ℂ) := by
  rw [pow_eq_diagonal hA, pow_eq_diagonal hB, trace_conj_diagonal_mul]
  simp only [spectralOverlap]
  generalize (hA.eigenvectorUnitary : Matrix m m ℂ) = U
  generalize (hB.eigenvectorUnitary : Matrix m m ℂ) = V
  have hP : Vᴴ * Y * U = (Uᴴ * Y * V)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hY.eq, mul_assoc]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [hP, conjTranspose_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    ← star_mul_self_eq_norm_sq, Complex.ofReal_pow, Complex.ofReal_pow]
  ring

theorem trace_mul_pow_mul_pow_re {A B Y : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hY : Y.IsHermitian) (r t : ℕ) :
    (trace (Y * A ^ r * Y * B ^ t)).re =
      ∑ k, ∑ l, spectralOverlap hA hB Y k l * hA.eigenvalues k ^ r * hB.eigenvalues l ^ t := by
  rw [trace_mul_pow_mul_pow hA hB hY, Complex.ofReal_re]

theorem sum_norm_sq_row_eq_one {W : Matrix m m ℂ} (hW : W * Wᴴ = 1) (k : m) :
    ∑ l, ‖W k l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hW k) k
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h3 : ∑ l, W k l * Wᴴ l k = ((∑ l, ‖W k l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [conjTranspose_apply, mul_comm _ (star _), star_mul_self_eq_norm_sq]
  rw [h3] at h
  exact_mod_cast h

theorem sum_norm_sq_column_eq_one {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (l : m) :
    ∑ k, ‖W k l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hW l) l
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h3 : ∑ k, Wᴴ l k * W k l = ((∑ k, ‖W k l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, star_mul_self_eq_norm_sq]
  rw [h3] at h
  exact_mod_cast h

theorem sum_spectralOverlap_one_left {A B : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : m) : ∑ l, spectralOverlap hA hB 1 k l = 1 := by
  have h1 := unitary_mul_conjTranspose hB.eigenvectorUnitary
  have h2 := conjTranspose_mul_unitary hA.eigenvectorUnitary
  simp only [spectralOverlap, Matrix.mul_one]
  generalize (hA.eigenvectorUnitary : Matrix m m ℂ) = U at h2 ⊢
  generalize (hB.eigenvectorUnitary : Matrix m m ℂ) = V at h1 ⊢
  apply sum_norm_sq_row_eq_one
  rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc V, h1, one_mul, h2]

theorem sum_spectralOverlap_one_right {A B : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (l : m) : ∑ k, spectralOverlap hA hB 1 k l = 1 := by
  have h1 := unitary_mul_conjTranspose hA.eigenvectorUnitary
  have h2 := conjTranspose_mul_unitary hB.eigenvectorUnitary
  simp only [spectralOverlap, Matrix.mul_one]
  generalize (hA.eigenvectorUnitary : Matrix m m ℂ) = U at h1 ⊢
  generalize (hB.eigenvectorUnitary : Matrix m m ℂ) = V at h2 ⊢
  apply sum_norm_sq_column_eq_one
  rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc U, h1, one_mul, h2]

theorem trace_pow_re {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℕ) :
    (trace (A ^ r)).re = ∑ k, hA.eigenvalues k ^ r := by
  have h := trace_mul_pow_mul_pow_re hA hA isHermitian_one r 0
  simp only [one_mul, mul_one, pow_zero] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, sum_spectralOverlap_one_left, one_mul]

end

end B0173
