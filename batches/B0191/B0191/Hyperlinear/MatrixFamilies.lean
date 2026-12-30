module

public import B0191.Hyperlinear.ConjugationAction

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

abbrev MatrixFamilySpace (ι : Type) [Fintype ι] (d : ℕ) :=
  PiLp 2 (fun _ : ι => MatrixSpace d)

def familyVector : (ι → ComplexMatrix d) →ₗ[ℂ] MatrixFamilySpace ι d where
  toFun X := WithLp.toLp 2 fun i => matrixVector (X i)
  map_add' X Y := by
    ext i : 1
    exact matrixVector_add (X i) (Y i)
  map_smul' c X := by
    ext i : 1
    change matrixVector (c • X i) = c • matrixVector (X i)
    rw [matrixVector, matrixVector, smul_comm]
    rfl

theorem familyVector_apply (X : ι → ComplexMatrix d) (i : ι) :
    familyVector X i = matrixVector (X i) := rfl

theorem familyVector_sq (X : ι → ComplexMatrix d) :
    ‖familyVector X‖ ^ 2 = ∑ i, ‖matrixVector (X i)‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem familyVector_mul_left (U : UnitaryMatrix d) (X : ι → ComplexMatrix d) :
    ‖familyVector (fun i => U.val * X i)‖ = ‖familyVector X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, familyVector_sq]
  simp only [matrixVector_mul_left_norm]

theorem familyVector_mul_right (U : UnitaryMatrix d) (X : ι → ComplexMatrix d) :
    ‖familyVector (fun i => X i * U.val)‖ = ‖familyVector X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, familyVector_sq]
  simp only [matrixVector_mul_right_norm]

def IsOrthogonalFamily (p : ι → ComplexMatrix d) : Prop :=
  (∀ i, star (p i) = p i) ∧ (∀ i, p i * p i = p i) ∧
    ∀ i j, i ≠ j → p i * p j = 0

namespace IsOrthogonalFamily

variable {p : ι → ComplexMatrix d} (hp : IsOrthogonalFamily p)

include hp

theorem sum_norm_sq (A : ComplexMatrix d) :
    ∑ i, ‖matrixVector (A * p i)‖ ^ 2 ≤ ‖matrixVector A‖ ^ 2 := by
  classical
  let v (i : ι) := matrixVector (A * p i)
  let x := matrixVector A
  have he (i j : ι) (h : i ≠ j) : ⟪v i, v j⟫_ℂ = 0 := by
    unfold v
    rw [matrixVector_inner, star_mul, hp.1, mul_assoc, Matrix.trace_mul_comm,
      mul_assoc, mul_assoc, hp.2.2 _ _ h.symm, mul_zero, mul_zero, Matrix.trace_zero, zero_div]
  have hs (i : ι) : ⟪v i, x⟫_ℂ = ⟪v i, v i⟫_ℂ := by
    unfold x v
    rw [matrixVector_inner, matrixVector_inner, ← mul_assoc _ A (p i),
      Matrix.trace_mul_comm _ (p i), star_mul, hp.1, ← mul_assoc, ← mul_assoc, hp.2.1]
  have hi : ⟪∑ i, v i, ∑ i, v i⟫_ℂ = ∑ i, ⟪v i, v i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact fun j _ h => he _ _ h.symm
    · simp
  have hix : ⟪∑ i, v i, x⟫_ℂ = ⟪∑ i, v i, ∑ i, v i⟫_ℂ := by
    rw [hi, sum_inner]
    exact Finset.sum_congr rfl fun i _ => hs i
  have hsum : ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hi, map_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  change ∑ i, ‖v i‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [← hsum]
  have h := sq_nonneg ‖∑ i, v i - x‖
  rw [norm_sub_sq (𝕜 := ℂ), hix, inner_self_eq_norm_sq] at h
  linarith

theorem mul_right (A : ComplexMatrix d) :
    ‖familyVector (fun i => A * p i)‖ ≤ ‖matrixVector A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
  exact hp.sum_norm_sq A

theorem mul_left (A : ComplexMatrix d) :
    ‖familyVector (fun i => p i * A)‖ ≤ ‖matrixVector A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
  have h := hp.sum_norm_sq (star A)
  rw [matrixVector_star_norm] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [← matrixVector_star_norm (p i * A), star_mul, hp.1]

theorem norm_le (hd : 0 < d) : ‖familyVector p‖ ≤ 1 := by
  have h := hp.mul_right 1
  simp only [one_mul] at h
  exact h.trans (matrixVector_unitary_norm hd 1).le

end IsOrthogonalFamily

end

end B0191
