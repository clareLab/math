module

public import B0191.Hyperlinear.UnitaryModels

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace
open Filter Topology

variable {n : ℕ}

def conjugateMatrix (U X : UnitaryMatrix n) : UnitaryMatrix n := U * X * U⁻¹

theorem conjugateMatrix_val (U X : UnitaryMatrix n) :
    (conjugateMatrix U X).val = U.val * X.val * star U.val := rfl

theorem conjugateMatrix_inner (U X Y : UnitaryMatrix n) :
    ⟪matrixVector (conjugateMatrix U X).val, matrixVector (conjugateMatrix U Y).val⟫_ℂ =
      ⟪matrixVector X.val, matrixVector Y.val⟫_ℂ := by
  exact (matrixVector_mul_right U⁻¹ (U.val * X.val) (U.val * Y.val)).trans
    (matrixVector_mul_left U _ _)

theorem matrixVector_star_norm (A : ComplexMatrix n) :
    ‖matrixVector (star A)‖ = ‖matrixVector A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (matrixVector (star A))),
    ← Real.sqrt_sq (norm_nonneg (matrixVector A)), matrixVector_norm_sq, matrixVector_norm_sq,
    Finset.sum_comm]
  simp [Matrix.star_apply]

theorem conjugateMatrix_distance (U V X : UnitaryMatrix n) :
    ‖matrixVector (conjugateMatrix U X).val - matrixVector (conjugateMatrix V X).val‖ ≤
      2 * ‖matrixVector (U.val - V.val)‖ := by
  rw [conjugateMatrix_val, conjugateMatrix_val, ← matrixVector_sub]
  have he : U.val * X.val * star U.val - V.val * X.val * star V.val =
      (U.val - V.val) * X.val * star U.val + V.val * X.val * star (U.val - V.val) := by
    rw [star_sub, sub_mul, sub_mul, mul_sub]
    abel
  rw [he, matrixVector_add, two_mul]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add ((matrixVector_mul_right_norm U⁻¹ ((U.val - V.val) * X.val)).trans
    (matrixVector_mul_right_norm X _)).le
    ((matrixVector_mul_left_norm (V * X) (star (U.val - V.val))).trans
      (matrixVector_star_norm _)).le

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G)

def orbit (n : ℕ) (X : UnitaryMatrix (U.size n)) (g : G) : MatrixSpace (U.size n) :=
  matrixVector (conjugateMatrix (U.unitary n g) X).val

theorem orbit_norm (n : ℕ) (X : UnitaryMatrix (U.size n)) (g : G) : ‖U.orbit n X g‖ = 1 :=
  matrixVector_unitary_norm (U.positive n) _

theorem conjugation_gram (X : ∀ n, UnitaryMatrix (U.size n)) :
    HasInvariantGram (fun n => U.orbit n (X n)) := by
  intro a g h
  have ht := ((U.multiplicative a g).const_mul 2).add ((U.multiplicative a h).const_mul 2)
  rw [mul_zero, add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with n
  let v (g) := conjugateMatrix (U.unitary n g) (X n)
  let y (g) := matrixVector (conjugateMatrix (U.unitary n a) (v g)).val
  have he (g) : ‖U.orbit n (X n) (a * g) - y g‖ ≤
      2 * ‖matrixVector ((U.unitary n (a * g)).val - (U.unitary n a).val *
        (U.unitary n g).val)‖ := by
    have hh := conjugateMatrix_distance (U.unitary n (a * g))
      (U.unitary n a * U.unitary n g) (X n)
    have h₁ : conjugateMatrix (U.unitary n a * U.unitary n g) (X n) =
        conjugateMatrix (U.unitary n a) (v g) := by
      simp [v, conjugateMatrix, mul_assoc]
    rw [h₁] at hh
    exact hh
  have hi : ⟪y g, y h⟫_ℂ = ⟪U.orbit n (X n) g, U.orbit n (X n) h⟫_ℂ :=
    conjugateMatrix_inner _ _ _
  rw [← hi, ← sub_add_sub_cancel _ ⟪y g, U.orbit n (X n) (a * h)⟫_ℂ,
    ← inner_sub_left, ← inner_sub_right]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · rw [orbit_norm, mul_one]
    exact he g
  · have hh : ‖y g‖ = 1 := matrixVector_unitary_norm (U.positive n) _
    rw [hh, one_mul]
    exact he h

end UnitaryModel

end

end B0191
