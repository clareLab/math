module

public import B0194.Rank.PolynomialDenominator
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public noncomputable section

namespace B0194

open Polynomial

variable {D : Type*} [DivisionRing D]

def RegularAtOne (F : PowerSeries D) (x : D) : Prop :=
  ∃ p q : D[X], evaluationAtOne q ≠ 0 ∧ F * q = p ∧ x * evaluationAtOne q = evaluationAtOne p

namespace RegularAtOne

variable {F G : PowerSeries D} {x y : D}

theorem polynomial (p : D[X]) : RegularAtOne (p : PowerSeries D) (evaluationAtOne p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem unique (hx : RegularAtOne F x) (hy : RegularAtOne F y) : x = y := by
  obtain ⟨p, q, hq, hp, he⟩ := hx
  obtain ⟨r, s, hs, hr, hf⟩ := hy
  obtain ⟨a, b, hb, ha⟩ := regular_common_multiple q s hq
  have hh : p * a = r * b := by
    apply Polynomial.coe_injective D
    rw [coe_mul, coe_mul, ← hp, ← hr, mul_assoc, mul_assoc, ← coe_mul, ← coe_mul, ha]
  have hv := congrArg evaluationAtOne hh
  rw [map_mul, map_mul, ← he, ← hf, mul_assoc, mul_assoc, ← map_mul, ha, map_mul] at hv
  exact mul_right_cancel₀ (mul_ne_zero hs hb) hv

theorem add (hx : RegularAtOne F x) (hy : RegularAtOne G y) : RegularAtOne (F + G) (x + y) := by
  obtain ⟨p, q, hq, hp, he⟩ := hx
  obtain ⟨r, s, hs, hr, hf⟩ := hy
  obtain ⟨a, b, hb, ha⟩ := regular_common_multiple q s hq
  refine ⟨p * a + r * b, s * b, by rw [map_mul]; exact mul_ne_zero hs hb, ?_, ?_⟩
  · have h : F * (↑(s * b) : PowerSeries D) = ↑(p * a) := by
      rw [← ha, coe_mul, ← mul_assoc, hp, coe_mul]
    rw [add_mul, h, coe_mul s, ← mul_assoc, hr, coe_add, coe_mul r]
  · have h : x * evaluationAtOne (s * b) = evaluationAtOne (p * a) := by
      rw [← ha, map_mul, ← mul_assoc, he, map_mul]
    rw [add_mul, h, map_mul evaluationAtOne s, ← mul_assoc, hf, map_add, map_mul evaluationAtOne r]

theorem mul (hx : RegularAtOne F x) (hy : RegularAtOne G y) : RegularAtOne (F * G) (x * y) := by
  obtain ⟨p, q, hq, hp, he⟩ := hx
  obtain ⟨r, s, hs, hr, hf⟩ := hy
  obtain ⟨a, b, hb, ha⟩ := regular_common_multiple q r hq
  refine ⟨p * a, s * b, by rw [map_mul]; exact mul_ne_zero hs hb, ?_, ?_⟩
  · rw [coe_mul, ← mul_assoc, mul_assoc F G, hr, mul_assoc, ← coe_mul r, ← ha, coe_mul,
      ← mul_assoc, hp, coe_mul]
  · rw [map_mul, ← mul_assoc, mul_assoc x y, hf, mul_assoc, ← map_mul evaluationAtOne r,
      ← ha, map_mul,
      ← mul_assoc, he, map_mul]

theorem inverse (hx : RegularAtOne F x) (hxy : x * y = 1) (hyx : y * x = 1)
    (n : ℕ) (hfg : F * G = PowerSeries.X ^ n) : RegularAtOne G y := by
  obtain ⟨p, q, hq, hp, he⟩ := hx
  have hn : x ≠ 0 := left_ne_zero_of_mul (hxy.symm ▸ one_ne_zero : x * y ≠ 0)
  have hfn : F ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    have hh := Polynomial.coe_eq_zero_iff.mp hp.symm
    rw [hh, map_zero] at he
    exact mul_ne_zero hn hq he
  refine ⟨X ^ n * q, p, he ▸ mul_ne_zero hn hq, ?_, ?_⟩
  · apply mul_left_cancel₀ hfn
    rw [← mul_assoc, hfg, coe_mul, coe_pow, coe_X, ← mul_assoc, ← PowerSeries.X_pow_mul,
      mul_assoc, hp]
  · rw [← he, ← mul_assoc, hyx, map_mul, map_pow, evaluationAtOne_X, one_pow]

end RegularAtOne

end B0194
