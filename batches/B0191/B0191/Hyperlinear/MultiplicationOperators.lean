module

public import B0191.Hyperlinear.OperatorContraction

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι : Type} [Fintype ι] {d : ℕ}

def leftMatrix (A : ComplexMatrix d) := operatorMatrix (LinearMap.mulLeft ℂ A)

def rightMatrix (A : ComplexMatrix d) := operatorMatrix (LinearMap.mulRight ℂ A)

theorem leftMatrix_apply (A : ComplexMatrix d) (a b c e : Fin d) :
    leftMatrix A (finProdFinEquiv (a, b)) (finProdFinEquiv (c, e)) =
      if b = e then A a c else 0 := by
  rw [leftMatrix, operatorMatrix_apply, LinearMap.mulLeft_apply]
  by_cases h : b = e
  · subst b
    simp [Matrix.mul_apply, Matrix.single_apply]
  simp [Matrix.mul_apply, h, Ne.symm h]

theorem rightMatrix_apply (A : ComplexMatrix d) (a b c e : Fin d) :
    rightMatrix A (finProdFinEquiv (a, b)) (finProdFinEquiv (c, e)) =
      if a = c then A e b else 0 := by
  rw [rightMatrix, operatorMatrix_apply, LinearMap.mulRight_apply]
  by_cases h : a = c
  · subst a
    simp [Matrix.mul_apply, Matrix.single_apply]
  simp [Matrix.mul_apply, h, Ne.symm h]

theorem leftMatrix_star (A : ComplexMatrix d) :
    leftMatrix (star A) = star (leftMatrix A) := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective q
  rw [Matrix.star_apply, leftMatrix_apply, leftMatrix_apply, Matrix.star_apply]
  by_cases h : b = e
  · simp [h]
  simp [h, Ne.symm h]

theorem rightMatrix_star (A : ComplexMatrix d) :
    rightMatrix (star A) = star (rightMatrix A) := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective q
  rw [Matrix.star_apply, rightMatrix_apply, rightMatrix_apply, Matrix.star_apply]
  by_cases h : a = c
  · simp [h]
  simp [h, Ne.symm h]

namespace IsContractiveFamily

variable {X : ι → ComplexMatrix d} (h : IsContractiveFamily X) (hd : 0 < d)

include h hd

theorem left_column :
    (1 - ∑ i, star (leftMatrix (X i)) * leftMatrix (X i)).PosSemidef :=
  operatorMatrix_contraction hd (fun i => LinearMap.mulLeft ℂ (X i)) h.2

theorem left_row :
    (1 - ∑ i, leftMatrix (X i) * star (leftMatrix (X i))).PosSemidef := by
  simpa only [leftMatrix_star, star_star] using h.adjoint.left_column hd

theorem right_column :
    (1 - ∑ i, star (rightMatrix (X i)) * rightMatrix (X i)).PosSemidef :=
  operatorMatrix_contraction hd (fun i => LinearMap.mulRight ℂ (X i)) h.1

theorem right_row :
    (1 - ∑ i, rightMatrix (X i) * star (rightMatrix (X i))).PosSemidef := by
  simpa only [rightMatrix_star, star_star] using h.adjoint.right_column hd

end IsContractiveFamily

end

end B0191
