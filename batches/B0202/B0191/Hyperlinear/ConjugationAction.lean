module

public import B0191.Hyperlinear.ConjugationOrbits

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace

variable {n : ℕ}

def entryEquiv (n : ℕ) : ComplexMatrix n ≃ₗ[ℂ] MatrixSpace n where
  toFun := entries
  invFun x := Matrix.of fun i j => x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entries_mul_left (U : UnitaryMatrix n) (A : ComplexMatrix n) :
    ‖entries (U.val * A)‖ = ‖entries A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (entries (U.val * A))),
    ← Real.sqrt_sq (norm_nonneg (entries A)), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), entries_inner, entries_inner, star_mul, mul_assoc,
    ← mul_assoc (star U.val), U.property.1, one_mul]

theorem entries_mul_right (U : UnitaryMatrix n) (A : ComplexMatrix n) :
    ‖entries (A * U.val)‖ = ‖entries A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (entries (A * U.val))),
    ← Real.sqrt_sq (norm_nonneg (entries A)), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), entries_inner, entries_inner, star_mul, mul_assoc,
    Matrix.trace_mul_comm, mul_assoc, mul_assoc, U.property.2, mul_one]

def conjugationAction (U : UnitaryMatrix n) : MatrixSpace n →ₗᵢ[ℂ] MatrixSpace n where
  toFun x := entryEquiv n (U.val * (entryEquiv n).symm x * (U⁻¹).val)
  map_add' x y := by simp only [map_add, mul_add, add_mul]
  map_smul' c x := by simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  norm_map' x := by
    change ‖entries (U.val * (entryEquiv n).symm x * (U⁻¹).val)‖ = ‖x‖
    rw [entries_mul_right, entries_mul_left]
    exact congrArg norm ((entryEquiv n).apply_symm_apply x)

theorem conjugationAction_apply (U : UnitaryMatrix n) (X : ComplexMatrix n) :
    conjugationAction U (matrixVector X) = matrixVector (U.val * X * (U⁻¹).val) := by
  rw [matrixVector, matrixVector, map_smul]
  rfl

namespace UnitaryModel

open Filter Topology

variable {G : Type} [Group G] (U : UnitaryModel G)

theorem action_error (a g : G) (n : ℕ) (X : UnitaryMatrix (U.size n)) :
    ‖U.orbit n X (a * g) - conjugationAction (U.unitary n a) (U.orbit n X g)‖ ≤
      2 * ‖matrixVector ((U.unitary n (a * g)).val - (U.unitary n a).val *
        (U.unitary n g).val)‖ := by
  have hh := conjugateMatrix_distance (U.unitary n (a * g))
    (U.unitary n a * U.unitary n g) X
  have h₁ : conjugateMatrix (U.unitary n a * U.unitary n g) X =
      conjugateMatrix (U.unitary n a) (conjugateMatrix (U.unitary n g) X) := by
    simp [conjugateMatrix, mul_assoc]
  rw [h₁] at hh
  unfold orbit
  rw [conjugationAction_apply]
  exact hh

theorem eventually_action_error (a g : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ X,
      ‖U.orbit n X (a * g) - conjugationAction (U.unitary n a) (U.orbit n X g)‖ ≤ ε := by
  have hh := (U.multiplicative a g).const_mul 2
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const hε] with n hn
  exact fun X => (U.action_error a g n X).trans hn.le

end UnitaryModel

end

end B0191
