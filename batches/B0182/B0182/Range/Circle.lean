module

public import B0057.Circle.Fractions

@[expose] public section

namespace B0182

open Function B0057

variable {p : ℕ}

theorem nsmul_circleDiv {p : ℕ} (hp : 0 < p) (k : ℕ) (n : ℤ) :
    p • circleDiv p (k + 1) n = circleDiv p k n := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [circleDiv_apply, circleDiv_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  rw [pow_succ]
  field_simp

theorem toCircle_eq_zero_iff [NeZero p] (a : ZMod p) : toCircle p a = 0 ↔ a = 0 := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_zero_iff (NeZero.pos p), pow_one,
    Int.natCast_dvd_natCast]
  constructor
  · intro h
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a))
  · rintro rfl
    simp

theorem toCircle_injective [NeZero p] : Injective (toCircle p) :=
  (injective_iff_map_eq_zero (toCircleHom p)).2 fun a ha => (toCircle_eq_zero_iff a).1 ha

theorem exists_toCircle [NeZero p] {u : UnitAddCircle} (hu : p • u = 0) :
    ∃ a : ZMod p, toCircle p a = u := by
  obtain ⟨m, hm, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos p)).1 hu
  refine ⟨m, ?_⟩
  rw [toCircle, ZMod.val_cast_of_lt hm, mul_one]

end B0182
