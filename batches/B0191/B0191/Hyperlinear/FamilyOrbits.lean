module

public import B0191.Hyperlinear.MatrixFamilies

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

def conjugateFamily (U : UnitaryMatrix d) (p : ι → ComplexMatrix d) :
    ι → ComplexMatrix d := fun i => U.val * p i * (U⁻¹).val

omit [Fintype ι] in
theorem conjugateFamily_mul (U V : UnitaryMatrix d) (p : ι → ComplexMatrix d) :
    conjugateFamily (U * V) p = conjugateFamily U (conjugateFamily V p) := by
  funext i
  simp [conjugateFamily, mul_assoc]

omit [Fintype ι] in
theorem conjugateFamily_one (p : ι → ComplexMatrix d) : conjugateFamily 1 p = p := by
  funext i
  simp [conjugateFamily]

def familyConjugation (U : UnitaryMatrix d) :
    MatrixFamilySpace ι d →ₗ[ℂ] MatrixFamilySpace ι d where
  toFun x := WithLp.toLp 2 fun i => conjugationAction U (x i)
  map_add' x y := by
    ext i : 1
    exact map_add (conjugationAction U) (x i) (y i)
  map_smul' c x := by
    ext i : 1
    exact map_smul (conjugationAction U) c (x i)

theorem familyConjugation_apply (U : UnitaryMatrix d) (p : ι → ComplexMatrix d) :
    familyConjugation U (familyVector p) = familyVector (conjugateFamily U p) := by
  ext i : 1
  exact conjugationAction_apply U (p i)

theorem familyConjugation_inner (U : UnitaryMatrix d) (x y : MatrixFamilySpace ι d) :
    ⟪familyConjugation U x, familyConjugation U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (conjugationAction U).inner_map_map (x i) (y i)

theorem familyVector_conjugate_norm (U : UnitaryMatrix d) (p : ι → ComplexMatrix d) :
    ‖familyVector (conjugateFamily U p)‖ = ‖familyVector p‖ :=
  (familyVector_mul_right U⁻¹ (fun i => U.val * p i)).trans (familyVector_mul_left U p)

theorem IsOrthogonalFamily.distance {p : ι → ComplexMatrix d} (hp : IsOrthogonalFamily p)
    (U V : UnitaryMatrix d) :
    ‖familyVector (conjugateFamily U p) - familyVector (conjugateFamily V p)‖ ≤
      2 * ‖matrixVector (U.val - V.val)‖ := by
  let A := U.val - V.val
  have he : conjugateFamily U p - conjugateFamily V p =
      (fun i => A * p i * (U⁻¹).val) + (fun i => V.val * (p i * star A)) := by
    funext i
    change U.val * p i * star U.val - V.val * p i * star V.val =
      (U.val - V.val) * p i * star U.val + V.val * (p i * star (U.val - V.val))
    rw [star_sub, sub_mul, sub_mul, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc]
    abel
  rw [← map_sub, he, map_add, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (familyVector_mul_right U⁻¹ (fun i => A * p i)).le.trans (hp.mul_right A)
  · exact (familyVector_mul_left V (fun i => p i * star A)).le.trans
      ((hp.mul_left (star A)).trans (matrixVector_star_norm A).le)

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G)

def familyOrbit (n : ℕ) (p : ι → ComplexMatrix (U.size n)) (g : G) :=
  familyVector (conjugateFamily (U.unitary n g) p)

theorem familyOrbit_norm (n : ℕ) {p : ι → ComplexMatrix (U.size n)}
    (hp : IsOrthogonalFamily p) (g : G) : ‖U.familyOrbit n p g‖ ≤ 1 :=
  (familyVector_conjugate_norm _ _).le.trans (hp.norm_le (U.positive n))

theorem family_action_error (a g : G) (n : ℕ) {p : ι → ComplexMatrix (U.size n)}
    (hp : IsOrthogonalFamily p) :
    ‖U.familyOrbit n p (a * g) -
      familyConjugation (U.unitary n a) (U.familyOrbit n p g)‖ ≤
      2 * ‖matrixVector ((U.unitary n (a * g)).val - (U.unitary n a).val *
        (U.unitary n g).val)‖ := by
  unfold familyOrbit
  rw [familyConjugation_apply, ← conjugateFamily_mul]
  exact hp.distance _ _

theorem family_gram {I : ℕ → Type} [∀ n, Fintype (I n)]
    {p : ∀ n, I n → ComplexMatrix (U.size n)} (hp : ∀ n, IsOrthogonalFamily (p n)) :
    HasInvariantGram (fun n => U.familyOrbit n (p n)) := by
  intro a g h
  have ht := ((U.multiplicative a g).const_mul 2).add ((U.multiplicative a h).const_mul 2)
  rw [mul_zero, add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with n
  let v := U.familyOrbit n (p n)
  let y (b) := familyConjugation (U.unitary n a) (v b)
  have hi : ⟪y g, y h⟫_ℂ = ⟪v g, v h⟫_ℂ := familyConjugation_inner _ _ _
  change ‖⟪v (a * g), v (a * h)⟫_ℂ - ⟪v g, v h⟫_ℂ‖ ≤ _
  rw [← hi, ← sub_add_sub_cancel _ ⟪y g, v (a * h)⟫_ℂ, ← inner_sub_left, ← inner_sub_right]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (U.familyOrbit_norm n (hp n) _)).trans
      (U.family_action_error a g n (hp n))
  · have hh : ‖y g‖ ≤ 1 := by
      unfold y v familyOrbit
      rw [familyConjugation_apply, familyVector_conjugate_norm]
      exact U.familyOrbit_norm n (hp n) g
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (U.family_action_error a h n (hp n))

end UnitaryModel

end

end B0191
