module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

public section

namespace B0199.Moment.Algebra

theorem cochainIdentity : CochainIdentity := by
  intro R _ _ M _ _ β hs f Y Z α u v
  have e1 : ∀ i j, β (Y i) (f j) = β (f j) (Y i) := fun i j => hs _ _
  have e2 : ∀ i j, β (Z i) (f j) = β (f j) (Z i) := fun i j => hs _ _
  have e3 : ∀ i j, β (Z i) (Y j) = β (Y j) (Z i) := fun i j => hs _ _
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  simp only [H₀, merge, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, hs (f 1) (f 0), hs (f 2) (f 0)]
  linear_combination (u 1 * v 2 * β (f 0) (f 0)) * h2

end B0199.Moment.Algebra
