module

public import B0191.Hyperlinear.FamilyCovariance

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι : Type} {d : ℕ}

def operatorMatrix (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) : ComplexMatrix (d * d) :=
  familyColumns fun a : Fin (d * d) =>
    f (Matrix.single (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 1)

theorem operatorMatrix_apply (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) (a b c e : Fin d) :
    operatorMatrix f (finProdFinEquiv (a, b)) (finProdFinEquiv (c, e)) =
      f (Matrix.single c e 1) a b := by
  rw [operatorMatrix, familyColumns_apply, Equiv.symm_apply_apply]

theorem operatorMatrix_mul (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (X : ι → ComplexMatrix d) :
    operatorMatrix f * familyColumns X = familyColumns (fun i => f (X i)) := by
  have he (a b : Fin d) (z : ℂ) :
      f (Matrix.single a b z) = z • f (Matrix.single a b 1) := by
    rw [← map_smul]
    congr 1
    ext i j
    simp [Matrix.single_apply]
  ext p i
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  rw [Matrix.mul_apply, ← Equiv.sum_comp
    (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)), Fintype.sum_prod_type, familyColumns_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (X i)]
  simp only [operatorMatrix_apply, familyColumns_apply, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [he c e (X i c e), Matrix.smul_apply, smul_eq_mul, mul_comm]

variable [Fintype ι]

theorem familyCovariance_map (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (X : ι → ComplexMatrix d) :
    familyCovariance (fun i => f (X i)) =
      operatorMatrix f * familyCovariance X * star (operatorMatrix f) := by
  rw [familyCovariance, familyCovariance, ← operatorMatrix_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

def covarianceMass (d : ℕ) (D : ComplexMatrix (d * d))
    (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d) : ℝ :=
  (operatorMatrix f * D * star (operatorMatrix f)).trace.re / d

theorem covarianceMass_eq (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (X : ι → ComplexMatrix d) :
    covarianceMass d (familyCovariance X) f = ‖familyVector (fun i => f (X i))‖ ^ 2 := by
  rw [covarianceMass, ← familyCovariance_map, familyCovariance_trace]

theorem covarianceMass_linear (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (A B : ComplexMatrix (d * d)) (s t : ℝ) :
    covarianceMass d (s • A + t • B) f =
      s * covarianceMass d A f + t * covarianceMass d B f := by
  simp only [covarianceMass, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, Complex.add_re,
    Complex.re_ofReal_mul, add_div, mul_div_assoc]

end

end B0191
