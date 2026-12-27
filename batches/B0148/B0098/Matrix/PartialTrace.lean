module

public import B0098.Matrix.Kraus
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder Kronecker

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

def partialTraceRight (M : Matrix (β × γ) (β × γ) ℂ) : Matrix β β ℂ :=
  fun b b' => ∑ c, M (b, c) (b', c)

def partialTraceLeft (M : Matrix (β × γ) (β × γ) ℂ) : Matrix γ γ ℂ :=
  fun c c' => ∑ b, M (b, c) (b, c')

def tensorBraRight (c : γ) : Matrix β (β × γ) ℂ := fun b p => if p = (b, c) then 1 else 0

def tensorBraLeft (b : β) : Matrix γ (β × γ) ℂ := fun c p => if p = (b, c) then 1 else 0

omit [Fintype β] [Fintype γ] in
theorem conjTranspose_tensorBraRight_apply (c : γ) (p : β × γ) (b : β) :
    (tensorBraRight c)ᴴ p b = if p = (b, c) then 1 else 0 := by
  simp only [tensorBraRight, conjTranspose_apply]
  split_ifs <;> simp

omit [Fintype β] [Fintype γ] in
theorem conjTranspose_tensorBraLeft_apply (b : β) (p : β × γ) (c : γ) :
    (tensorBraLeft b)ᴴ p c = if p = (b, c) then 1 else 0 := by
  simp only [tensorBraLeft, conjTranspose_apply]
  split_ifs <;> simp

theorem partialTraceRight_eq_sum (M : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceRight M = ∑ c, tensorBraRight c * M * (tensorBraRight c)ᴴ := by
  ext b b'
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, tensorBraRight,
    conjTranspose_tensorBraRight_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem partialTraceLeft_eq_sum (M : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceLeft M = ∑ b, tensorBraLeft b * M * (tensorBraLeft b)ᴴ := by
  ext c c'
  simp only [partialTraceLeft, Matrix.sum_apply, Matrix.mul_apply, tensorBraLeft,
    conjTranspose_tensorBraLeft_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem tensorBraRight_mul_kronecker (c : γ) (C : Matrix β β ℂ) :
    tensorBraRight c * (C ⊗ₖ (1 : Matrix γ γ ℂ)) = C * tensorBraRight c := by
  ext b p
  obtain ⟨x, d⟩ := p
  simp only [Matrix.mul_apply, tensorBraRight, kroneckerMap_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single x]
  · by_cases h : c = d
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

omit [DecidableEq β] in
theorem partialTraceRight_kronecker_mul_mul (C D : Matrix β β ℂ) (M : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceRight ((C ⊗ₖ (1 : Matrix γ γ ℂ)) * M * (D ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) =
      C * partialTraceRight M * Dᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  ext b b'
  simp only [partialTraceRight, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq β] in
theorem trace_kronecker_mul (C : Matrix β β ℂ) (M : Matrix (β × γ) (β × γ) ℂ) :
    ((C ⊗ₖ (1 : Matrix γ γ ℂ)) * M).trace = (C * partialTraceRight M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq β] [DecidableEq γ] in
theorem trace_partialTraceRight (M : Matrix (β × γ) (β × γ) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Fintype.sum_prod_type]

theorem posSemidef_partialTraceRight {M : Matrix (β × γ) (β × γ) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  rw [partialTraceRight_eq_sum]
  exact posSemidef_kraus _ hM

theorem posSemidef_partialTraceLeft {M : Matrix (β × γ) (β × γ) ℂ} (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  rw [partialTraceLeft_eq_sum]
  exact posSemidef_kraus _ hM

omit [Fintype β] [DecidableEq β] [DecidableEq γ] in
theorem partialTraceRight_sub (M N : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceRight (M - N) = partialTraceRight M - partialTraceRight N := by
  ext b b'
  simp [partialTraceRight, Finset.sum_sub_distrib]

omit [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem partialTraceLeft_sub (M N : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceLeft (M - N) = partialTraceLeft M - partialTraceLeft N := by
  ext c c'
  simp [partialTraceLeft, Finset.sum_sub_distrib]

omit [DecidableEq β] [Fintype γ] [DecidableEq γ] in
theorem partialTraceLeft_add (M N : Matrix (β × γ) (β × γ) ℂ) :
    partialTraceLeft (M + N) = partialTraceLeft M + partialTraceLeft N := by
  ext c c'
  simp [partialTraceLeft, Finset.sum_add_distrib]

end B0098
