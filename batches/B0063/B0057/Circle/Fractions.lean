module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace B0057

open Function

noncomputable def toCircle (p : ℕ) (a : ZMod p) : UnitAddCircle :=
  (((a.val : ℝ) / p : ℝ) : UnitAddCircle)

noncomputable def circleDiv (p k : ℕ) : ℤ →+ UnitAddCircle :=
  zmultiplesHom UnitAddCircle (((1 : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle)

theorem circleDiv_apply (p k : ℕ) (n : ℤ) :
    circleDiv p k n = (((n : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
  rw [circleDiv, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]

theorem circleDiv_eq_zero_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    circleDiv p k n = 0 ↔ (p : ℤ) ^ k ∣ n := by
  have hpk : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [circleDiv_apply, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hpk] at hm
    refine ⟨m, ?_⟩
    exact_mod_cast (by rw [← hm]; ring : (n : ℝ) = (p : ℝ) ^ k * m)
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    field_simp

theorem circleDiv_eq_iff {p : ℕ} (hp : 0 < p) (k : ℕ) (m n : ℤ) :
    circleDiv p k m = circleDiv p k n ↔ (p : ℤ) ^ k ∣ m - n := by
  rw [← sub_eq_zero, ← map_sub, circleDiv_eq_zero_iff hp]

theorem circleDiv_pow_mul {p : ℕ} (hp : 0 < p) (k j : ℕ) (n : ℤ) :
    circleDiv p (k + j) ((p : ℤ) ^ j * n) = circleDiv p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [circleDiv_apply, circleDiv_apply]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem toCircle_eq_circleDiv (p : ℕ) (a : ZMod p) : toCircle p a = circleDiv p 1 a.val := by
  rw [circleDiv_apply, pow_one, Int.cast_natCast]
  rfl

variable {p : ℕ}

theorem circleDiv_one_eq [NeZero p] (n : ℤ) : circleDiv p 1 n = toCircle p (n : ZMod p) := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_iff (NeZero.pos p), pow_one]
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 ?_
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem toCircle_add [NeZero p] (a b : ZMod p) :
    toCircle p (a + b) = toCircle p a + toCircle p b := by
  rw [toCircle_eq_circleDiv p a, toCircle_eq_circleDiv p b, ← map_add, circleDiv_one_eq]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem toCircle_zero : toCircle p 0 = 0 := by
  simp [toCircle]

noncomputable def toCircleHom (p : ℕ) [NeZero p] : ZMod p →+ UnitAddCircle where
  toFun := toCircle p
  map_zero' := toCircle_zero
  map_add' := toCircle_add

theorem toCircleHom_apply [NeZero p] (a : ZMod p) : toCircleHom p a = toCircle p a := rfl

theorem toCircle_mul [NeZero p] (c a : ZMod p) : toCircle p (c * a) = c.val • toCircle p a := by
  rw [← toCircleHom_apply, ← toCircleHom_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem toCircle_neg [NeZero p] (a : ZMod p) : toCircle p (-a) = -toCircle p a :=
  map_neg (toCircleHom p) a

theorem toCircle_sub [NeZero p] (a b : ZMod p) :
    toCircle p (a - b) = toCircle p a - toCircle p b :=
  map_sub (toCircleHom p) a b

theorem nsmul_prime_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (v : V) :
    p • v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end B0057
