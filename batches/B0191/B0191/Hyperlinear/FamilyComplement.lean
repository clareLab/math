module

public import B0191.Hyperlinear.FamilyPairing

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ι → ComplexMatrix d}

def familyComplement (X : ι → ComplexMatrix d) := 1 - familyPairing X X

def extendedFamily (X : ι → ComplexMatrix d) : Option ι → ComplexMatrix d
  | none => familyComplement X
  | some i => X i

theorem familyComplement_star (X : ι → ComplexMatrix d) :
    star (familyComplement X) = familyComplement X := by
  rw [familyComplement, star_sub, star_one, familyPairing_star]

theorem familyVector_option (Y : Option ι → ComplexMatrix d) :
    ‖familyVector Y‖ ^ 2 = ‖matrixVector (Y none)‖ ^ 2 +
      ‖familyVector (fun i => Y (some i))‖ ^ 2 := by
  rw [familyVector_sq, familyVector_sq, Fintype.sum_option]

theorem IsContractiveFamily.extend (hx : IsContractiveFamily X)
    (he : ∑ i, star (X i) * X i = ∑ i, X i * star (X i)) :
    IsContractiveFamily (extendedFamily X) := by
  constructor
  · intro A
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_option]
    exact hx.complement_bound A
  · intro A
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_option,
      ← matrixVector_star_norm (extendedFamily X none * A),
      ← familyVector_star, ← matrixVector_star_norm A]
    have hh : familyPairing (fun i => star (X i)) (fun i => star (X i)) =
        familyPairing X X := by simpa only [familyPairing, star_star] using he
    have hu := hx.adjoint.complement_bound (star A)
    rw [hh] at hu
    simp only [extendedFamily, star_mul, familyComplement_star]
    exact hu

theorem familyPairing_conjugate (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    familyPairing (conjugateFamily u X) (conjugateFamily u X) =
      u.val * familyPairing X X * star u.val := by
  rw [familyPairing, familyPairing, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change u.val * X i * star u.val * star (u.val * X i * star u.val) = _
  simp only [star_mul, star_star, mul_assoc, ← mul_assoc (star u.val) u.val, u.property.1,
    one_mul]

theorem familyComplement_conjugate (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    u.val * familyComplement X * (u⁻¹).val = familyComplement (conjugateFamily u X) := by
  rw [familyComplement, familyComplement, familyPairing_conjugate, mul_sub, mul_one, sub_mul,
    show u.val * (u⁻¹).val = 1 from u.property.2]
  rfl

theorem familyDisplacement_extend (hx : IsContractiveFamily X) (u : UnitaryMatrix d) :
    familyDisplacement (extendedFamily X) u ^ 2 ≤ 5 * familyDisplacement X u ^ 2 := by
  rw [familyDisplacement, ← map_sub, familyVector_option]
  change ‖matrixVector (u.val * familyComplement X * (u⁻¹).val - familyComplement X)‖ ^ 2 +
    ‖familyVector (conjugateFamily u X - X)‖ ^ 2 ≤ _
  rw [familyComplement_conjugate, familyComplement, familyComplement, sub_sub_sub_cancel_left,
    matrixVector_sub, norm_sub_rev, ← matrixVector_sub, map_sub, familyDisplacement]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (familyPairing_distance (hx.conjugate u) hx) 2
  linarith only [hh]

theorem familyFunctional_extend (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    familyFunctional R X + ‖matrixVector (familyComplement X)‖ ^ 2 ≤
      familyFunctional R (extendedFamily X) := by
  have he (i : ι) : applyToFamily R (extendedFamily X) (some i) = applyToFamily R X i := by
    ext a b
    simp only [applyToFamily, columnFamily, Matrix.of_apply, Matrix.mul_apply, familyColumns,
      extendedFamily]
  rw [familyFunctional, familyFunctional, familyVector_option, familyVector_option]
  simp only [he, extendedFamily]
  linarith only [sq_nonneg ‖matrixVector (applyToFamily R (extendedFamily X) none)‖]

end

end B0191
