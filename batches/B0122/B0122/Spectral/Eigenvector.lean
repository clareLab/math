module

public import B0077.Spectral.Interpolation

@[expose] public section

namespace B0122

open B0077
open Matrix Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_mulVec_of_mulVec_eq {A : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ} (h : A *ᵥ v = μ • v)
    (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem aeval_mulVec_of_mulVec_eq {A : Matrix n n ℂ} {v : n → ℂ} {μ : ℝ}
    (h : A *ᵥ v = (μ : ℂ) • v) (p : ℝ[X]) : (aeval A p) *ᵥ v = ((p.eval μ : ℝ) : ℂ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, Complex.ofReal_add, add_smul]
  | monomial k r =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      smul_mulVec, pow_mulVec_of_mulVec_eq h, eval_monomial]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring

theorem cfc_mulVec_of_mulVec_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : n → ℂ} {μ : ℝ}
    (h : A *ᵥ v = (μ : ℂ) • v) (f : ℝ → ℝ) : hA.cfc f *ᵥ v = (f μ : ℂ) • v := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq (insert μ (Finset.univ.image hA.eigenvalues)) f
  rw [cfc_eq_aeval _ hA (fun k => Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))) hp,
    aeval_mulVec_of_mulVec_eq h, hp μ (Finset.mem_insert_self _ _)]

end B0122
