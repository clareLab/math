module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0145.Modulus

theorem pow_le_pow_of_le' {Λ a b : ℕ} (hΛ : 1 ≤ Λ) (h : a ≤ b) : Λ ^ a ≤ Λ ^ b :=
  Nat.pow_le_pow_right hΛ h

theorem succ_le_pow_succ {Λ a x : ℕ} (hΛ : 2 ≤ Λ) (h : x ≤ Λ ^ a) : x + 1 ≤ Λ ^ (a + 1) := by
  have h1 : 1 ≤ Λ ^ a := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

theorem bound_add {Λ a b c x y S : ℕ} (hΛ : 2 ≤ Λ) (ha : a ≤ c) (hb : b ≤ c)
    (hx : x ≤ Λ ^ a * S) (hy : y ≤ Λ ^ b * S) : x + y ≤ Λ ^ (c + 1) * S := by
  have h1 : Λ ^ a ≤ Λ ^ c := Nat.pow_le_pow_right (by omega) ha
  have h2 : Λ ^ b ≤ Λ ^ c := Nat.pow_le_pow_right (by omega) hb
  have h3 : Λ ^ a * S ≤ Λ ^ c * S := Nat.mul_le_mul_right _ h1
  have h4 : Λ ^ b * S ≤ Λ ^ c * S := Nat.mul_le_mul_right _ h2
  have h5 : 2 * (Λ ^ c * S) ≤ Λ ^ (c + 1) * S := by
    rw [pow_succ, mul_comm (Λ ^ c) Λ, mul_assoc]
    exact Nat.mul_le_mul_right _ hΛ
  omega

theorem bound_mul {Λ a b c x S : ℕ} (hc : c ≤ Λ ^ a) (hx : x ≤ Λ ^ b * S) :
    c * x ≤ Λ ^ (a + b) * S := by
  rw [pow_add, mul_assoc]
  exact Nat.mul_le_mul hc hx

theorem bound_mono {Λ a b x S : ℕ} (hΛ : 1 ≤ Λ) (hab : a ≤ b) (hx : x ≤ Λ ^ a * S) :
    x ≤ Λ ^ b * S :=
  hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hΛ hab))

theorem bound_of_le {Λ x S : ℕ} (h : x ≤ S) : x ≤ Λ ^ 0 * S := by
  rw [pow_zero, one_mul]
  exact h

theorem pow_bound_mul {Λ a b x y : ℕ} (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) : x * y ≤ Λ ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem pow_bound_add {Λ a b c x y : ℕ} (hΛ : 2 ≤ Λ) (ha : a ≤ c) (hb : b ≤ c)
    (hx : x ≤ Λ ^ a) (hy : y ≤ Λ ^ b) : x + y ≤ Λ ^ (c + 1) := by
  have := bound_add (S := 1) hΛ ha hb (hx.trans (mul_one _).ge) (hy.trans (mul_one _).ge)
  rwa [mul_one] at this

theorem pow_bound_pow {Λ a x : ℕ} (hx : x ≤ Λ ^ a) (j : ℕ) : x ^ j ≤ Λ ^ (a * j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx j

theorem le_pow_one {Λ x : ℕ} (h : x ≤ Λ) : x ≤ Λ ^ 1 := by rw [pow_one]; exact h

end B0145.Modulus
