module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

noncomputable def hilbertSchmidtSq (X : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j)

noncomputable def hilbertSchmidtNorm (X : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (hilbertSchmidtSq X)

noncomputable def euclideanSq (x : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

def IsContraction (C : Matrix ι κ ℂ) : Prop :=
  ∀ x : κ → ℂ, euclideanSq (C *ᵥ x) ≤ euclideanSq x

theorem hilbertSchmidtSq_nonneg (X : Matrix ι κ ℂ) : 0 ≤ hilbertSchmidtSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem euclideanSq_nonneg (x : ι → ℂ) : 0 ≤ euclideanSq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hilbertSchmidtNorm_nonneg (X : Matrix ι κ ℂ) : 0 ≤ hilbertSchmidtNorm X :=
  Real.sqrt_nonneg _

theorem hilbertSchmidtNorm_sq (X : Matrix ι κ ℂ) :
    hilbertSchmidtNorm X ^ 2 = hilbertSchmidtSq X :=
  Real.sq_sqrt (hilbertSchmidtSq_nonneg X)

theorem re_conj_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply]

theorem euclideanSq_eq (x : ι → ℂ) : euclideanSq x = (star x ⬝ᵥ x).re := by
  simp [euclideanSq, dotProduct, Complex.re_sum, Complex.normSq_apply]

theorem hilbertSchmidtSq_eq_sum_columns (X : Matrix ι κ ℂ) :
    hilbertSchmidtSq X = ∑ j, euclideanSq fun i => X i j := by
  unfold hilbertSchmidtSq euclideanSq
  exact Finset.sum_comm

theorem hilbertSchmidtSq_eq_trace (X : Matrix ι κ ℂ) :
    hilbertSchmidtSq X = (Xᴴ * X).trace.re := by
  rw [hilbertSchmidtSq_eq_sum_columns]
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, euclideanSq,
    re_conj_mul_self]

theorem hilbertSchmidtSq_conjTranspose (X : Matrix ι κ ℂ) :
    hilbertSchmidtSq Xᴴ = hilbertSchmidtSq X := by
  unfold hilbertSchmidtSq
  rw [Finset.sum_comm]
  simp [Complex.normSq_conj]

theorem hilbertSchmidtNorm_conjTranspose (X : Matrix ι κ ℂ) :
    hilbertSchmidtNorm Xᴴ = hilbertSchmidtNorm X := by
  rw [hilbertSchmidtNorm, hilbertSchmidtSq_conjTranspose, hilbertSchmidtNorm]

theorem euclideanSq_mulVec (C : Matrix ι κ ℂ) (x : κ → ℂ) :
    euclideanSq (C *ᵥ x) = (star x ⬝ᵥ ((Cᴴ * C) *ᵥ x)).re := by
  rw [euclideanSq_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem IsContraction.hilbertSchmidtSq_mul_le {C : Matrix ι κ ℂ} (hC : IsContraction C)
    (X : Matrix κ μ ℂ) : hilbertSchmidtSq (C * X) ≤ hilbertSchmidtSq X := by
  rw [hilbertSchmidtSq_eq_sum_columns, hilbertSchmidtSq_eq_sum_columns]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : (fun i => (C * X) i j) = C *ᵥ fun k => X k j := by
    funext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [h]
  exact hC _

theorem hilbertSchmidtSq_mul_le_of_isContraction {C : Matrix κ μ ℂ} (hC : IsContraction Cᴴ)
    (X : Matrix ι κ ℂ) : hilbertSchmidtSq (X * C) ≤ hilbertSchmidtSq X := by
  rw [← hilbertSchmidtSq_conjTranspose, conjTranspose_mul, ← hilbertSchmidtSq_conjTranspose X]
  exact hC.hilbertSchmidtSq_mul_le _

theorem IsContraction.mul {C : Matrix ι κ ℂ} {D : Matrix κ μ ℂ} (hC : IsContraction C)
    (hD : IsContraction D) : IsContraction (C * D) := fun x => by
  rw [← mulVec_mulVec]
  exact (hC _).trans (hD x)

theorem isContraction_of_isIdempotentElem [DecidableEq κ] {C : Matrix ι κ ℂ}
    (hH : (Cᴴ * C)ᴴ = Cᴴ * C) (hI : IsIdempotentElem (Cᴴ * C)) : IsContraction C := by
  intro x
  set P := Cᴴ * C
  have h1 : euclideanSq (P *ᵥ x) = euclideanSq (C *ᵥ x) := by
    rw [euclideanSq_mulVec, euclideanSq_mulVec, hH, hI.eq]
  have e : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hH, sub_mul, one_mul, mul_sub, mul_one, hI.eq,
      sub_self, sub_zero]
  have h2 : euclideanSq ((1 - P) *ᵥ x) = (star x ⬝ᵥ ((1 - P) *ᵥ x)).re := by
    rw [euclideanSq_mulVec, e]
  have h3 : euclideanSq x = euclideanSq (C *ᵥ x) + euclideanSq ((1 - P) *ᵥ x) := by
    rw [h2, euclideanSq_mulVec, euclideanSq_eq, ← Complex.add_re, ← dotProduct_add,
      ← add_mulVec, add_sub_cancel, one_mulVec]
  rw [h3]
  linarith [euclideanSq_nonneg ((1 - P) *ᵥ x)]

theorem isContraction_of_conjTranspose_mul_self_eq_one [DecidableEq κ] {C : Matrix ι κ ℂ}
    (h : Cᴴ * C = 1) : IsContraction C :=
  isContraction_of_isIdempotentElem (by rw [h, conjTranspose_one]) (by rw [h]; exact
    IsIdempotentElem.one)

theorem isContraction_of_mem_unitaryGroup [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : IsContraction U :=
  isContraction_of_conjTranspose_mul_self_eq_one (mem_unitaryGroup_iff'.mp hU)

theorem isContraction_conjTranspose_of_mem_unitaryGroup [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : IsContraction Uᴴ :=
  isContraction_of_conjTranspose_mul_self_eq_one (by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hU)

theorem conjTranspose_mem_unitaryGroup [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : Uᴴ ∈ unitaryGroup ι ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem hU

theorem IsContraction.hilbertSchmidtNorm_mul_le {C : Matrix ι κ ℂ} (hC : IsContraction C)
    (X : Matrix κ μ ℂ) : hilbertSchmidtNorm (C * X) ≤ hilbertSchmidtNorm X :=
  Real.sqrt_le_sqrt (hC.hilbertSchmidtSq_mul_le X)

theorem hilbertSchmidtNorm_mul_le_of_isContraction {C : Matrix κ μ ℂ} (hC : IsContraction Cᴴ)
    (X : Matrix ι κ ℂ) : hilbertSchmidtNorm (X * C) ≤ hilbertSchmidtNorm X :=
  Real.sqrt_le_sqrt (hilbertSchmidtSq_mul_le_of_isContraction hC X)

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem hilbertSchmidtNorm_eq_norm (X : Matrix ι κ ℂ) : hilbertSchmidtNorm X = ‖X‖ := by
  rw [frobenius_norm_def, hilbertSchmidtNorm, hilbertSchmidtSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Complex.sq_norm]

theorem hilbertSchmidtNorm_add_le (X Y : Matrix ι κ ℂ) :
    hilbertSchmidtNorm (X + Y) ≤ hilbertSchmidtNorm X + hilbertSchmidtNorm Y := by
  simp only [hilbertSchmidtNorm_eq_norm]
  exact norm_add_le X Y

theorem hilbertSchmidtNorm_sub_le (X Y : Matrix ι κ ℂ) :
    hilbertSchmidtNorm (X - Y) ≤ hilbertSchmidtNorm X + hilbertSchmidtNorm Y := by
  simp only [hilbertSchmidtNorm_eq_norm]
  exact norm_sub_le X Y

theorem hilbertSchmidtNorm_sub_le_sub_add (X Y Z : Matrix ι κ ℂ) :
    hilbertSchmidtNorm (X - Z) ≤ hilbertSchmidtNorm (X - Y) + hilbertSchmidtNorm (Y - Z) := by
  simp only [hilbertSchmidtNorm_eq_norm]
  exact norm_sub_le_norm_sub_add_norm_sub X Y Z

theorem hilbertSchmidtNorm_neg (X : Matrix ι κ ℂ) :
    hilbertSchmidtNorm (-X) = hilbertSchmidtNorm X := by
  simp only [hilbertSchmidtNorm_eq_norm, norm_neg]

theorem hilbertSchmidtNorm_sub_comm (X Y : Matrix ι κ ℂ) :
    hilbertSchmidtNorm (X - Y) = hilbertSchmidtNorm (Y - X) := by
  simp only [hilbertSchmidtNorm_eq_norm]
  exact norm_sub_rev X Y

end Frobenius

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem hilbertSchmidtSq_unitary_mul {U : Matrix σ σ ℂ} (hU : U ∈ unitaryGroup σ ℂ)
    (X : Matrix σ κ ℂ) : hilbertSchmidtSq (U * X) = hilbertSchmidtSq X := by
  refine le_antisymm ((isContraction_of_mem_unitaryGroup hU).hilbertSchmidtSq_mul_le X) ?_
  calc hilbertSchmidtSq X = hilbertSchmidtSq (Uᴴ * (U * X)) := by
        rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU,
          Matrix.one_mul]
    _ ≤ _ := (isContraction_conjTranspose_of_mem_unitaryGroup hU).hilbertSchmidtSq_mul_le _

theorem hilbertSchmidtSq_mul_unitary {U : Matrix σ σ ℂ} (hU : U ∈ unitaryGroup σ ℂ)
    (X : Matrix κ σ ℂ) : hilbertSchmidtSq (X * U) = hilbertSchmidtSq X := by
  rw [← hilbertSchmidtSq_conjTranspose, conjTranspose_mul,
    hilbertSchmidtSq_unitary_mul (conjTranspose_mem_unitaryGroup hU),
    hilbertSchmidtSq_conjTranspose]

end B0191.Spectral
