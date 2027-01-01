module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Ring.Defs

@[expose] public section

namespace B0207

theorem commutator_mul_eq_zero {R : Type*} [Ring R] {x y c d : R} (h : y * c = x * d)
    (hcx : Commute c x) (hdx : Commute d x) : (x * y - y * x) * c = 0 := by
  have h1 : x * y * c = x * x * d := by
    rw [mul_assoc x y c, h, ← mul_assoc x x d]
  have h2 : y * x * c = x * x * d := by
    rw [mul_assoc y x c, ← hcx.eq, ← mul_assoc y c x, h, mul_assoc x d x, hdx.eq,
      ← mul_assoc x x d]
  rw [sub_mul, h1, h2, sub_self]

end B0207
