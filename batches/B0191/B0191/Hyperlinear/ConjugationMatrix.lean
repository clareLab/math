module

public import B0191.Hyperlinear.CovarianceMultiplier

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {d : ℕ}

theorem eq_of_applyToFamily_eq {L R : ComplexMatrix (d * d)}
    (h : ∀ X : Fin (d * d) → ComplexMatrix d, applyToFamily L X = applyToFamily R X) :
    L = R := by
  have he := congrArg familyColumns (h (columnFamily (d := d) 1))
  simp only [applyToFamily, familyColumns_columnFamily, Matrix.mul_one] at he
  exact he

theorem applyToFamily_leftMatrix {ι : Type} (A : ComplexMatrix d) (X : ι → ComplexMatrix d) :
    applyToFamily (leftMatrix A) X = fun i => A * X i :=
  applyToFamily_operatorMatrix _ _

theorem applyToFamily_rightMatrix {ι : Type} (A : ComplexMatrix d) (X : ι → ComplexMatrix d) :
    applyToFamily (rightMatrix A) X = fun i => X i * A :=
  applyToFamily_operatorMatrix _ _

def conjugationMatrix (u : UnitaryMatrix d) :=
  rightMatrix (star u.val) * leftMatrix u.val

theorem applyToFamily_conjugationMatrix {ι : Type} (u : UnitaryMatrix d)
    (X : ι → ComplexMatrix d) :
    applyToFamily (conjugationMatrix u) X = conjugateFamily u X := by
  rw [conjugationMatrix, applyToFamily_comp, applyToFamily_leftMatrix, applyToFamily_rightMatrix]
  rfl

theorem conjugationMatrix_star (u : UnitaryMatrix d) :
    star (conjugationMatrix u) = conjugationMatrix u⁻¹ := by
  apply eq_of_applyToFamily_eq
  intro X
  rw [applyToFamily_conjugationMatrix, conjugationMatrix, star_mul, ← leftMatrix_star,
    ← rightMatrix_star, star_star, applyToFamily_comp, applyToFamily_rightMatrix,
    applyToFamily_leftMatrix]
  funext i
  change star u.val * (X i * u.val) = star u.val * X i * ((u⁻¹)⁻¹).val
  rw [inv_inv, mul_assoc]

theorem conjugationMatrix_mul (u v : UnitaryMatrix d) :
    conjugationMatrix u * conjugationMatrix v = conjugationMatrix (u * v) := by
  apply eq_of_applyToFamily_eq
  intro X
  simp only [applyToFamily_comp, applyToFamily_conjugationMatrix, conjugateFamily_mul]

theorem conjugationMatrix_one : conjugationMatrix (1 : UnitaryMatrix d) = 1 := by
  apply eq_of_applyToFamily_eq
  intro X
  rw [applyToFamily_conjugationMatrix, conjugateFamily_one, applyToFamily, Matrix.one_mul,
    columnFamily_familyColumns]

theorem conjugationMatrix_unitary (u : UnitaryMatrix d) :
    conjugationMatrix u ∈ Matrix.unitaryGroup (Fin (d * d)) ℂ := by
  constructor
  · rw [conjugationMatrix_star, conjugationMatrix_mul, inv_mul_cancel, conjugationMatrix_one]
  rw [conjugationMatrix_star, conjugationMatrix_mul, mul_inv_cancel, conjugationMatrix_one]

theorem familyCovariance_conjugate {ι : Type} [Fintype ι] (u : UnitaryMatrix d)
    (X : ι → ComplexMatrix d) :
    familyCovariance (conjugateFamily u X) =
      conjugationMatrix u * familyCovariance X * star (conjugationMatrix u) := by
  rw [← applyToFamily_conjugationMatrix, familyCovariance_applyToFamily]

end

end B0191
