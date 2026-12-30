module

public import B0191.Hyperlinear.UnitaryOperators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ι → ComplexMatrix d}

theorem IsContractiveFamily.unitary_left (h : IsContractiveFamily X) (v : UnitaryMatrix d) :
    IsContractiveFamily (fun i => v.val * X i) := by
  constructor
  · intro A
    have hh := (h.1 (A * v.val)).trans_eq (matrixVector_mul_right_norm v A)
    simpa only [mul_assoc] using hh
  · intro A
    simp only [mul_assoc]
    rw [familyVector_mul_left v (fun i => X i * A)]
    exact h.2 A

theorem familyDisplacement_left_eq (X : ι → ComplexMatrix d) (u v : UnitaryMatrix d) :
    familyDisplacement (fun i => v.val * X i) u =
      ‖familyVector (fun i => (u.val * v.val - v.val * u.val) * X i) +
        familyVector (fun i => v.val * (u.val * X i - X i * u.val))‖ := by
  rw [familyDisplacement_eq, ← map_add]
  congr 2
  funext i
  simp only [Pi.add_apply, sub_mul, mul_sub, mul_assoc]
  abel

theorem familyDisplacement_left (h : IsContractiveFamily X) (u v : UnitaryMatrix d) :
    familyDisplacement (fun i => v.val * X i) u ≤
      unitaryDistance (u * v) (v * u) + familyDisplacement X u := by
  rw [familyDisplacement_left_eq, familyDisplacement_eq]
  refine (norm_add_le _ _).trans (add_le_add (h.1 _) ?_)
  exact (familyVector_mul_left v (fun i => u.val * X i - X i * u.val)).le

theorem unitaryDistance_left (h : IsContractiveFamily X) (u v : UnitaryMatrix d) :
    unitaryDistance (u * v) (v * u) ≤
      familyDisplacement (fun i => v.val * X i) u + familyDisplacement X u +
        2 * ‖matrixVector (familyComplement X)‖ := by
  let A := u.val * v.val - v.val * u.val
  have he : A = A * familyPairing X X + A * familyComplement X := by
    rw [familyComplement, mul_sub, mul_one]
    abel
  change ‖matrixVector A‖ ≤ _
  conv_lhs => rw [he, matrixVector_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← familyPairing_mul]
    refine (h.pairing_le _).trans ?_
    let Y := familyVector (fun i => v.val * (u.val * X i - X i * u.val))
    let Z := familyVector (fun i => A * X i)
    have hh := norm_sub_le (Z + Y) Y
    rw [add_sub_cancel_right] at hh
    have hy : ‖Y‖ = familyDisplacement X u := by
      rw [familyDisplacement_eq]
      exact familyVector_mul_left v _
    rw [familyDisplacement_left_eq, ← hy]
    exact hh
  · unfold A
    rw [sub_mul, matrixVector_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (matrixVector_mul_left_norm (u * v) _).le (matrixVector_mul_left_norm (v * u) _).le)

end

end B0191
