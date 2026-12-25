module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0055

def polyBound (C r : ℕ) : ℕ := C * (1 + r) ^ C

theorem one_le_one_add_pow (r C : ℕ) : 1 ≤ (1 + r) ^ C :=
  Nat.one_le_pow _ _ (by omega)

theorem polyBound_mono {C C' r r' : ℕ} (hC : C ≤ C') (hr : r ≤ r') :
    polyBound C r ≤ polyBound C' r' := by
  unfold polyBound
  apply Nat.mul_le_mul hC
  calc (1 + r) ^ C ≤ (1 + r) ^ C' := Nat.pow_le_pow_right (by omega) hC
    _ ≤ (1 + r') ^ C' := Nat.pow_le_pow_left (by omega) _

theorem le_polyBound_const (c r : ℕ) : c ≤ polyBound c r := by
  unfold polyBound
  exact Nat.le_mul_of_pos_right _ (one_le_one_add_pow r c)

theorem polyBound_add {a b r C₁ C₂ : ℕ} (ha : a ≤ polyBound C₁ r) (hb : b ≤ polyBound C₂ r) :
    a + b ≤ polyBound (C₁ + C₂) r := by
  unfold polyBound at *
  have h₁ : (1 + r) ^ C₁ ≤ (1 + r) ^ (C₁ + C₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : (1 + r) ^ C₂ ≤ (1 + r) ^ (C₁ + C₂) := Nat.pow_le_pow_right (by omega) (by omega)
  calc a + b ≤ C₁ * (1 + r) ^ (C₁ + C₂) + C₂ * (1 + r) ^ (C₁ + C₂) := by
        have := Nat.mul_le_mul_left C₁ h₁
        have := Nat.mul_le_mul_left C₂ h₂
        omega
    _ = (C₁ + C₂) * (1 + r) ^ (C₁ + C₂) := by ring

theorem polyBound_mul {a b r C₁ C₂ : ℕ} (ha : a ≤ polyBound C₁ r) (hb : b ≤ polyBound C₂ r) :
    a * b ≤ polyBound (C₁ * C₂ + C₁ + C₂) r := by
  unfold polyBound at *
  calc a * b ≤ (C₁ * (1 + r) ^ C₁) * (C₂ * (1 + r) ^ C₂) := Nat.mul_le_mul ha hb
    _ = (C₁ * C₂) * (1 + r) ^ (C₁ + C₂) := by ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * (1 + r) ^ (C₁ * C₂ + C₁ + C₂) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem polyBound_comp {a r C₁ C₂ : ℕ} (ha : a ≤ polyBound C₁ r) :
    polyBound C₂ a ≤ polyBound (C₂ * (1 + C₁) ^ C₂ + C₁ * C₂) r := by
  unfold polyBound at *
  have h1 : 1 + a ≤ (1 + C₁) * (1 + r) ^ C₁ := by
    have := one_le_one_add_pow r C₁
    nlinarith
  calc C₂ * (1 + a) ^ C₂ ≤ C₂ * ((1 + C₁) * (1 + r) ^ C₁) ^ C₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (C₂ * (1 + C₁) ^ C₂) * (1 + r) ^ (C₁ * C₂) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (C₂ * (1 + C₁) ^ C₂ + C₁ * C₂) * (1 + r) ^ (C₂ * (1 + C₁) ^ C₂ + C₁ * C₂) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem pow_le_polyBound (r k : ℕ) : (1 + r) ^ k ≤ polyBound (k + 1) r := by
  unfold polyBound
  calc (1 + r) ^ k ≤ (1 + r) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (k + 1) * (1 + r) ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)

end B0055
