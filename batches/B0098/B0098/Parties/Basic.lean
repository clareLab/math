module

public import B0098.Matrix.PartialTrace

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder Kronecker

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

def restrictIn (S : Finset Λ) (x : Cfg X) : CfgIn X S := fun i => x i.1

def restrictOut (S : Finset Λ) (x : Cfg X) : CfgOut X S := fun i => x i.1

def splitEquiv (S : Finset Λ) : Cfg X ≃ CfgIn X S × CfgOut X S where
  toFun x := (restrictIn X S x, restrictOut X S x)
  invFun p := join X S p.1 p.2
  left_inv x := by
    funext i
    simp only [join, restrictIn, restrictOut]
    split_ifs <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp only [join, restrictIn, dite_eq_left i.2]
    · funext i
      simp only [join, restrictOut, dite_eq_right i.2]

def ampliation (S : Finset Λ) (C : Matrix (CfgIn X S) (CfgIn X S) ℂ) :
    Matrix (Cfg X) (Cfg X) ℂ :=
  (C ⊗ₖ (1 : Matrix (CfgOut X S) (CfgOut X S) ℂ)).submatrix (splitEquiv X S) (splitEquiv X S)

omit [∀ i, DecidableEq (X i)] in
theorem marginal_eq_partialTraceRight (S : Finset Λ) (M : Matrix (Cfg X) (Cfg X) ℂ) :
    marginal X S M =
      partialTraceRight (M.submatrix (splitEquiv X S).symm (splitEquiv X S).symm) :=
  rfl

theorem submatrix_mul_mul_submatrix {α δ : Type} [Fintype α] [Fintype δ] (e : α ≃ δ)
    (A B : Matrix δ δ ℂ) (M : Matrix α α ℂ) :
    (A.submatrix e e * M * B.submatrix e e).submatrix e.symm e.symm =
      A * M.submatrix e.symm e.symm * B := by
  have hM : M = (M.submatrix e.symm e.symm).submatrix e e := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [hM, submatrix_mul_equiv, submatrix_mul_equiv]
  simp only [submatrix_submatrix, Equiv.self_comp_symm, Equiv.symm_comp_self, submatrix_id_id]

theorem marginal_ampliation_mul_mul (S : Finset Λ) (C D : Matrix (CfgIn X S) (CfgIn X S) ℂ)
    (M : Matrix (Cfg X) (Cfg X) ℂ) :
    marginal X S (ampliation X S C * M * (ampliation X S D)ᴴ) =
      C * marginal X S M * Dᴴ := by
  rw [marginal_eq_partialTraceRight, marginal_eq_partialTraceRight, ampliation, ampliation,
    conjTranspose_submatrix, submatrix_mul_mul_submatrix, partialTraceRight_kronecker_mul_mul]

theorem trace_submatrix_mul {α δ : Type} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    (e : α ≃ δ) (A : Matrix δ δ ℂ) (M : Matrix α α ℂ) :
    (A.submatrix e e * M).trace = (A * M.submatrix e.symm e.symm).trace := by
  have h := submatrix_mul_mul_submatrix e A 1 M
  rw [submatrix_one_equiv, Matrix.mul_one, Matrix.mul_one] at h
  rw [← h, trace_submatrix_equiv]

theorem trace_ampliation_mul (S : Finset Λ) (C : Matrix (CfgIn X S) (CfgIn X S) ℂ)
    (M : Matrix (Cfg X) (Cfg X) ℂ) :
    (ampliation X S C * M).trace = (C * marginal X S M).trace := by
  rw [ampliation, trace_submatrix_mul, trace_kronecker_mul, marginal_eq_partialTraceRight]

theorem ampliation_mul (S : Finset Λ) (C D : Matrix (CfgIn X S) (CfgIn X S) ℂ) :
    ampliation X S (C * D) = ampliation X S C * ampliation X S D := by
  rw [ampliation, ampliation, ampliation, submatrix_mul_equiv, ← mul_kronecker_mul,
    Matrix.one_mul]

omit [∀ i, Fintype (X i)] in
theorem ampliation_conjTranspose (S : Finset Λ) (C : Matrix (CfgIn X S) (CfgIn X S) ℂ) :
    ampliation X S Cᴴ = (ampliation X S C)ᴴ := by
  rw [ampliation, ampliation, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [∀ i, Fintype (X i)] in
theorem ampliation_one (S : Finset Λ) : ampliation X S 1 = 1 := by
  rw [ampliation, one_kronecker_one, submatrix_one_equiv]

omit [∀ i, Fintype (X i)] in
theorem ampliation_sub (S : Finset Λ) (C D : Matrix (CfgIn X S) (CfgIn X S) ℂ) :
    ampliation X S (C - D) = ampliation X S C - ampliation X S D := by
  ext x y
  simp [ampliation, kroneckerMap_apply, sub_mul]

theorem posSemidef_ampliation (S : Finset Λ) {C : Matrix (CfgIn X S) (CfgIn X S) ℂ}
    (hC : C.PosSemidef) : (ampliation X S C).PosSemidef := by
  have hg := cfc_sqrt_mul_self hC
  have hgh := conjTranspose_cfc hC.1 Real.sqrt
  generalize hC.1.cfc Real.sqrt = g at hg hgh
  rw [← hg, ampliation_mul]
  have h := posSemidef_conjTranspose_mul_self (ampliation X S g)
  rwa [← ampliation_conjTranspose, hgh] at h

theorem posSemidef_one_sub_ampliation (S : Finset Λ) {C : Matrix (CfgIn X S) (CfgIn X S) ℂ}
    (hC : (1 - Cᴴ * C).PosSemidef) :
    (1 - (ampliation X S C)ᴴ * ampliation X S C).PosSemidef := by
  rw [← ampliation_conjTranspose, ← ampliation_mul, ← ampliation_one X S, ← ampliation_sub]
  exact posSemidef_ampliation X S hC

theorem posSemidef_marginal (S : Finset Λ) {M : Matrix (Cfg X) (Cfg X) ℂ} (hM : M.PosSemidef) :
    (marginal X S M).PosSemidef := by
  rw [marginal_eq_partialTraceRight]
  exact posSemidef_partialTraceRight ((posSemidef_submatrix_equiv _).mpr hM)

omit [∀ i, DecidableEq (X i)] in
theorem trace_marginal (S : Finset Λ) (M : Matrix (Cfg X) (Cfg X) ℂ) :
    (marginal X S M).trace = M.trace := by
  rw [marginal_eq_partialTraceRight, trace_partialTraceRight, trace_submatrix_equiv]

omit [∀ i, DecidableEq (X i)] in
theorem marginal_sub (S : Finset Λ) (M N : Matrix (Cfg X) (Cfg X) ℂ) :
    marginal X S (M - N) = marginal X S M - marginal X S N := by
  ext u u'
  simp only [marginal, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem marginal_mono (S : Finset Λ) {M N : Matrix (Cfg X) (Cfg X) ℂ} (h : (N - M).PosSemidef) :
    (marginal X S N - marginal X S M).PosSemidef := by
  rw [← marginal_sub]
  exact posSemidef_marginal X S h

end B0098
