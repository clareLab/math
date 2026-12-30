module

public import B0191.Hyperlinear.CovarianceUniqueness

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {m d : ℕ}

def transposeReindex (e : Equiv.Perm (Fin m)) (A : ComplexMatrix m) : ComplexMatrix m :=
  Aᵀ.submatrix e e

theorem transposeReindex_mul (e : Equiv.Perm (Fin m)) (A B : ComplexMatrix m) :
    transposeReindex e (A * B) = transposeReindex e B * transposeReindex e A := by
  simp only [transposeReindex, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

theorem transposeReindex_trace (e : Equiv.Perm (Fin m)) (A : ComplexMatrix m) :
    (transposeReindex e A).trace = A.trace :=
  Equiv.sum_comp e (fun i => A i i)

theorem covarianceObjective_transposeReindex (e : Equiv.Perm (Fin m))
    {A : ComplexMatrix m} (ha : A.PosSemidef) (he : (transposeReindex e A).PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    covarianceObjective c (transposeReindex e A) = covarianceObjective c A := by
  have hh : transposeReindex e (1 + c • A) = 1 + c • transposeReindex e A := by
    ext i j
    simp [transposeReindex, Matrix.one_apply]
  have h₁ : transposeReindex e (1 : ComplexMatrix m) = 1 := by
    rw [transposeReindex, Matrix.transpose_one, Matrix.submatrix_one_equiv]
  have hr : resolvent (c • transposeReindex e A) = transposeReindex e (resolvent (c • A)) := by
    have hu := congrArg (transposeReindex e) (resolvent_mul (ha.smul hc))
    rw [transposeReindex_mul, hh, h₁] at hu
    calc
      _ = resolvent (c • transposeReindex e A) * 1 := (mul_one _).symm
      _ = _ := by
        conv_lhs => rhs; rw [← hu]
        rw [← mul_assoc, resolvent_mul (he.smul hc), one_mul]
  rw [covarianceObjective, covarianceObjective, hr, transposeReindex_trace,
    ← transposeReindex_mul, transposeReindex_trace, Matrix.trace_mul_comm]

def transposeIndex (d : ℕ) : Equiv.Perm (Fin (d * d)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem transposeIndex_apply (i j : Fin d) :
    transposeIndex d (finProdFinEquiv (i, j)) = finProdFinEquiv (j, i) := by
  simp only [transposeIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable {ι : Type} [Fintype ι]

theorem familyCovariance_adjoint (X : ι → ComplexMatrix d) :
    familyCovariance (fun i => star (X i)) = transposeReindex (transposeIndex d)
      (familyCovariance X) := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective q
  simp only [transposeReindex, Matrix.submatrix_apply, Matrix.transpose_apply, transposeIndex_apply,
    familyCovariance_apply, Matrix.star_apply, star_star, mul_comm]

theorem covarianceObjective_adjoint (X : ι → ComplexMatrix d) {c : ℝ} (hc : 0 ≤ c) :
    covarianceObjective c (familyCovariance (fun i => star (X i))) =
      covarianceObjective c (familyCovariance X) := by
  rw [familyCovariance_adjoint]
  apply covarianceObjective_transposeReindex _ (familyCovariance_posSemidef X) _ hc
  rw [← familyCovariance_adjoint]
  exact familyCovariance_posSemidef _

end

end B0191
