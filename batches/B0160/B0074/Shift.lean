module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace B0074

theorem pow_val_add {M : Type*} [Monoid M] {m : ℕ} [NeZero m] {x : M} (hx : x ^ m = 1)
    (a b : ZMod m) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem pow_val_mul {M : Type*} [Monoid M] {m : ℕ} {x : M} (hx : x ^ m = 1) (a b : ZMod m) :
    x ^ (a * b).val = (x ^ b.val) ^ a.val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hx, ← pow_mul, mul_comm]

variable (D : Type*) (m : ℕ)

def shiftHom : Multiplicative (ZMod m) →* Equiv.Perm (D × ZMod m) where
  toFun a := Equiv.prodCongr (Equiv.refl D) (Equiv.addRight a.toAdd)
  map_one' := Equiv.ext fun p => Prod.ext rfl (by simp)
  map_mul' a b := Equiv.ext fun p => Prod.ext rfl (by simp [add_comm, add_left_comm])

theorem shiftHom_apply (a : Multiplicative (ZMod m)) (p : D × ZMod m) :
    shiftHom D m a p = (p.1, p.2 + a.toAdd) :=
  rfl

def shift : Equiv.Perm (D × ZMod m) :=
  shiftHom D m (Multiplicative.ofAdd 1)

theorem shift_zpow (i : ℤ) :
    shift D m ^ i = shiftHom D m (Multiplicative.ofAdd (i : ZMod m)) := by
  rw [shift, ← map_zpow, ← ofAdd_zsmul, zsmul_one]

theorem shift_pow (i : ℕ) :
    shift D m ^ i = shiftHom D m (Multiplicative.ofAdd (i : ZMod m)) := by
  rw [← zpow_natCast, shift_zpow, Int.cast_natCast]

theorem shift_pow_self : shift D m ^ m = 1 := by
  rw [shift_pow, ZMod.natCast_self, ofAdd_zero, map_one]

end B0074
