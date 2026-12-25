module

public import B0119.Statements.Main

@[expose] public section

namespace B0119

theorem neZero_of_prime {p : ℕ} [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

attribute [local instance] neZero_of_prime

def reduction (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

def secondDigit (p : ℕ) (a : ZMod (p ^ 2)) : ZMod p := ((a.val / p : ℕ) : ZMod p)

def digitShift (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨zmultiplesHom (ZMod (p ^ 2)) (p : ZMod (p ^ 2)), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← sq,
      ZMod.natCast_self]⟩

variable {p : ℕ} [hp : Fact p.Prime]

theorem reduction_apply (a : ZMod (p ^ 2)) : reduction p a = (a.val : ZMod p) := by
  rw [reduction, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem reduction_natCast (n : ℕ) : reduction p n = n :=
  map_natCast _ n

theorem twistMap_apply (q : ZMod p × ZMod (p ^ 2) × ZMod p) :
    twistMap p q = (q.1, reduction p q.2.1, q.2.2 - q.1 * secondDigit p q.2.1) := by
  rw [twistMap, reduction_apply, secondDigit]

theorem digitShift_apply (m : ZMod p) : digitShift p m = ((m.val * p : ℕ) : ZMod (p ^ 2)) := by
  have h : m = ((m.val : ℤ) : ZMod p) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [h]
  rw [digitShift, ZMod.lift_coe]
  simp [zmultiplesHom_apply]

theorem val_mul_lt_sq (m : ZMod p) : m.val * p < p ^ 2 := by
  have h1 := ZMod.val_lt m
  have h2 := hp.out.pos
  nlinarith

theorem lt_sq : p < p ^ 2 := by
  have h := hp.out.two_le
  nlinarith

theorem div_mod_sq (N m : ℕ) : (N + m * p) % p ^ 2 / p = (N / p + m) % p := by
  rw [sq, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hp.out.pos]

theorem secondDigit_add_digitShift (a : ZMod (p ^ 2)) (m : ZMod p) :
    secondDigit p (a + digitShift p m) = secondDigit p a + m := by
  rw [secondDigit, secondDigit, digitShift_apply, ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (val_mul_lt_sq m), div_mod_sq, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_zmod_val]

theorem reduction_digitShift (m : ZMod p) : reduction p (digitShift p m) = 0 := by
  rw [digitShift_apply, reduction_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]

theorem digitShift_one : digitShift p 1 = (p : ZMod (p ^ 2)) := by
  rw [digitShift_apply, ZMod.val_one, one_mul]

theorem digitShift_injective : Function.Injective (digitShift p) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  rw [digitShift_apply, ZMod.natCast_eq_zero_iff, sq] at hm
  have h1 : p ∣ m.val := Nat.dvd_of_mul_dvd_mul_right hp.out.pos hm
  have h2 : m.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt m)
  exact (ZMod.val_eq_zero m).1 h2

theorem exists_digitShift_eq {a : ZMod (p ^ 2)} (ha : reduction p a = 0) :
    ∃ m, digitShift p m = a := by
  rw [reduction_apply, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨t, ht⟩ := ha
  refine ⟨(t : ZMod p), ?_⟩
  have htp : t < p := by
    have h := ZMod.val_lt a
    rw [ht, sq] at h
    exact Nat.lt_of_mul_lt_mul_left h
  rw [digitShift_apply, ZMod.val_natCast, Nat.mod_eq_of_lt htp, mul_comm, ← ht,
    ZMod.natCast_zmod_val]

theorem reduction_eq_zero_of_mem {a : ZMod (p ^ 2)}
    (ha : a ∈ AddSubgroup.zmultiples (p : ZMod (p ^ 2))) : reduction p a = 0 := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
  rw [map_zsmul, reduction_natCast, ZMod.natCast_self, smul_zero]

theorem secondDigit_natCast_self : secondDigit p (p : ZMod (p ^ 2)) = 1 := by
  rw [secondDigit, ZMod.val_natCast, Nat.mod_eq_of_lt lt_sq, Nat.div_self hp.out.pos,
    Nat.cast_one]

theorem secondDigit_zero : secondDigit p 0 = 0 := by
  rw [secondDigit, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]

end B0119
