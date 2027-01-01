module

public import B0191.Hyperlinear.UniformAverages
public import B0191.Statements.Groups
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace

variable {n : ℕ}

abbrev ComplexMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev UnitaryMatrix (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

abbrev MatrixSpace (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)

def entries (A : ComplexMatrix n) : MatrixSpace n :=
  WithLp.toLp 2 fun i => A i.1 i.2

def matrixVector (A : ComplexMatrix n) : MatrixSpace n :=
  ((Real.sqrt n : ℂ)⁻¹) • entries A

theorem matrixVector_sub (A B : ComplexMatrix n) :
    matrixVector (A - B) = matrixVector A - matrixVector B := by
  rw [matrixVector, matrixVector, matrixVector, ← smul_sub]
  rfl

theorem matrixVector_add (A B : ComplexMatrix n) :
    matrixVector (A + B) = matrixVector A + matrixVector B := by
  rw [matrixVector, matrixVector, matrixVector, ← smul_add]
  rfl

theorem entries_inner (A B : ComplexMatrix n) :
    ⟪entries A, entries B⟫_ℂ = (star A * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [entries, Matrix.star_apply, mul_comm, RCLike.inner_apply]

theorem matrixVector_inner (A B : ComplexMatrix n) :
    ⟪matrixVector A, matrixVector B⟫_ℂ = (star A * B).trace / n := by
  have he : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [matrixVector, matrixVector, inner_smul_left, inner_smul_right, entries_inner]
  simp only [Complex.conj_inv, Complex.conj_ofReal]
  rw [← mul_assoc, ← mul_inv, he, div_eq_inv_mul]

theorem matrixVector_norm_sq (A : ComplexMatrix n) :
    ‖matrixVector A‖ ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / n := by
  rw [matrixVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, div_eq_inv_mul]
  rfl

theorem matrixVector_unitary_norm (hn : 0 < n) (U : UnitaryMatrix n) :
    ‖matrixVector U.val‖ = 1 := by
  have he := matrixVector_inner U.val U.val
  rw [U.property.1, Matrix.trace_one, Fintype.card_fin,
    div_self (by exact_mod_cast hn.ne'), inner_self_eq_norm_sq_to_K] at he
  have hh : ‖matrixVector U.val‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa using he
  nlinarith [norm_nonneg (matrixVector U.val)]

theorem matrixVector_mul_left (U : UnitaryMatrix n) (A B : ComplexMatrix n) :
    ⟪matrixVector (U.val * A), matrixVector (U.val * B)⟫_ℂ =
      ⟪matrixVector A, matrixVector B⟫_ℂ := by
  rw [matrixVector_inner, matrixVector_inner, star_mul, mul_assoc, ← mul_assoc (star U.val),
    U.property.1, one_mul]

theorem matrixVector_mul_right (U : UnitaryMatrix n) (A B : ComplexMatrix n) :
    ⟪matrixVector (A * U.val), matrixVector (B * U.val)⟫_ℂ =
      ⟪matrixVector A, matrixVector B⟫_ℂ := by
  rw [matrixVector_inner, matrixVector_inner, star_mul, mul_assoc, Matrix.trace_mul_comm,
    mul_assoc, mul_assoc, U.property.2, mul_one]

theorem matrixVector_mul_left_norm (U : UnitaryMatrix n) (A : ComplexMatrix n) :
    ‖matrixVector (U.val * A)‖ = ‖matrixVector A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (matrixVector (U.val * A))),
    ← Real.sqrt_sq (norm_nonneg (matrixVector A)), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), matrixVector_mul_left]

theorem matrixVector_mul_right_norm (U : UnitaryMatrix n) (A : ComplexMatrix n) :
    ‖matrixVector (A * U.val)‖ = ‖matrixVector A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (matrixVector (A * U.val))),
    ← Real.sqrt_sq (norm_nonneg (matrixVector A)), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), matrixVector_mul_right]

end

end B0191
