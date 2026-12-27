module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0169

def roundExponent (d : ℕ) : ℕ := (2 ^ d + 3 * d + 4 + d * d) * 3 ^ (2 ^ d)

def roundFactor (d : ℕ) : ℕ := (d + 1) * 2 ^ d

theorem self_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem factorial_le_two_pow (d : ℕ) : d.factorial ≤ 2 ^ (d * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, show (d + 1) * (d + 1) = (2 * d + 1) + d * d by ring, pow_add]
    exact Nat.mul_le_mul (le_trans (by omega) (self_lt_two_pow (2 * d + 1)).le) ih

theorem two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [pow_succ]
      have := ih hn'
      omega

theorem one_le_roundExponent (d : ℕ) : 1 ≤ roundExponent d :=
  Nat.mul_pos (by positivity) (by positivity)

theorem roundExponent_le_pow (d j : ℕ) : roundExponent d ≤ roundExponent d ^ (j + 1) := by
  calc roundExponent d = roundExponent d ^ 1 := (pow_one _).symm
    _ ≤ roundExponent d ^ (j + 1) :=
      Nat.pow_le_pow_right (one_le_roundExponent d) (by omega)

theorem round_count_le (d N κ : ℕ)
    (hκ : κ ≤ N + N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N))) :
    κ + 1 ≤ (N + 1) ^ (2 ^ d + 3 * d + 4 + d * d) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hκ
    subst hκ
    simp
  have hu2 : 2 ≤ N + 1 := by omega
  have hF := factorial_le_two_pow d
  have h1 : (2 * N + 1) ^ d ≤ 2 ^ d * (N + 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  have h2 : N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) ≤
      2 ^ (2 * d + 1 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) := by
    calc N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N))
        ≤ (N + 1) * 2 ^ d * (2 ^ (d * d) * 2 ^ (2 ^ d) * (2 ^ d * (N + 1) ^ d) *
            (2 * (N + 1))) := by
          gcongr <;> omega
      _ = 2 ^ (2 * d + 1 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) := by ring
  have h3 : N + 1 ≤ 2 ^ (2 * d + 1 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) := by
    calc N + 1 = 1 * (N + 1) ^ 1 := by ring
      _ ≤ 2 ^ (2 * d + 1 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) :=
        Nat.mul_le_mul Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) (by omega))
  calc κ + 1 ≤ N + 1 + N * 2 ^ d *
        (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) := by omega
    _ ≤ 2 ^ (2 * d + 1 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) * 2 := by omega
    _ = 2 ^ (2 * d + 2 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) := by ring
    _ ≤ (N + 1) ^ (2 * d + 2 + d * d + 2 ^ d) * (N + 1) ^ (d + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu2 _)
    _ = (N + 1) ^ (2 ^ d + 3 * d + 4 + d * d) := by rw [← pow_add]; congr 1; ring

theorem round_count_pow_le (d N κ : ℕ)
    (hκ : κ ≤ N + N * 2 ^ d * (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N))) :
    (κ + 1) ^ (3 ^ (2 ^ d)) ≤ (N + 1) ^ roundExponent d := by
  calc (κ + 1) ^ (3 ^ (2 ^ d)) ≤ ((N + 1) ^ (2 ^ d + 3 * d + 4 + d * d)) ^ (3 ^ (2 ^ d)) :=
        Nat.pow_le_pow_left (round_count_le d N κ hκ) _
    _ = (N + 1) ^ roundExponent d := by unfold roundExponent; rw [← pow_mul]

theorem three_pow_le (d : ℕ) : 3 ^ (2 ^ d) ≤ 2 ^ (2 ^ (d + 1)) := by
  calc 3 ^ (2 ^ d) ≤ 4 ^ (2 ^ d) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 ^ (d + 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring

theorem roundExponent_le (k : ℕ) :
    roundExponent (k + 1) ≤ 2 ^ (4 * 2 ^ k + 2 * k + 4) := by
  have hk : k + 1 ≤ 2 ^ k := self_lt_two_pow k
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e1 : (2 : ℕ) ^ (2 * k + 4) = 16 * (2 ^ k * 2 ^ k) := by ring
  have e2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have h1 : 2 ^ (k + 1) + 3 * (k + 1) + 4 + (k + 1) * (k + 1) ≤ 2 ^ (2 * k + 4) := by
    rw [e1, e2]
    nlinarith [Nat.mul_le_mul hk hk, Nat.mul_le_mul hP1 hP1, Nat.mul_le_mul hk hP1]
  unfold roundExponent
  calc (2 ^ (k + 1) + 3 * (k + 1) + 4 + (k + 1) * (k + 1)) * 3 ^ (2 ^ (k + 1))
      ≤ 2 ^ (2 * k + 4) * 2 ^ (2 ^ (k + 1 + 1)) := Nat.mul_le_mul h1 (three_pow_le _)
    _ = 2 ^ (4 * 2 ^ k + 2 * k + 4) := by rw [← pow_add]; congr 1; ring

theorem explicit_exponent_le (d ρ : ℕ) (hρ : ρ + 1 ≤ 2 ^ (d - 1)) :
    3 ^ (2 ^ d) * roundExponent d ^ ρ ≤ 2 ^ (2 * 4 ^ d) := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hρ0
  · rw [pow_zero, mul_one]
    refine (three_pow_le d).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
    rw [pow_succ]
    omega
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [show (0 : ℕ) - 1 = 0 from rfl, pow_zero] at hρ
      omega
    · exact ⟨d - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega] at hρ
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk : k + 2 ≤ 2 * 2 ^ k := by
    have := self_lt_two_pow (k + 1)
    rw [pow_succ] at this
    omega
  have hX : ρ * (4 * 2 ^ k + 2 * k + 4) + 4 * 2 ^ k ≤ 2 * (4 * (2 ^ k * 2 ^ k)) := by
    have h1 : (ρ + 1) * (4 * 2 ^ k + 2 * k + 4) ≤ 2 ^ k * (4 * 2 ^ k + 2 * k + 4) :=
      Nat.mul_le_mul_right _ hρ
    have h2 : 2 ^ k * (k + 2) ≤ 2 ^ k * (2 * 2 ^ k) := Nat.mul_le_mul_left _ hk
    nlinarith
  have hpow : 2 * 4 ^ (k + 1) = 2 * (4 * (2 ^ k * 2 ^ k)) := by
    rw [← mul_pow, pow_succ]
    ring
  calc 3 ^ (2 ^ (k + 1)) * roundExponent (k + 1) ^ ρ
      ≤ 2 ^ (2 ^ (k + 1 + 1)) * (2 ^ (4 * 2 ^ k + 2 * k + 4)) ^ ρ :=
        Nat.mul_le_mul (three_pow_le _) (Nat.pow_le_pow_left (roundExponent_le k) _)
    _ = 2 ^ (ρ * (4 * 2 ^ k + 2 * k + 4) + 4 * 2 ^ k) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (2 * 4 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by rw [hpow]; exact hX)

theorem explicit_factor_le (d ρ : ℕ) (hρ : ρ + 1 ≤ 2 ^ (d - 1)) :
    d + ρ * roundFactor d ≤ 2 ^ (2 * 4 ^ d) := by
  have h1 := self_lt_two_pow d
  have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 * d + 1 ≤ 2 * 4 ^ d := by
    have h4 : (4 : ℕ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
    rw [h4]
    nlinarith
  have h5 : (d + 1) * 2 ^ d ≤ 2 ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have h6 : d ≤ 2 ^ d * 2 ^ (2 * d) :=
    le_trans h1.le (Nat.le_mul_of_pos_right _ (by positivity))
  have h7 : ρ * ((d + 1) * 2 ^ d) ≤ 2 ^ d * 2 ^ (2 * d) := Nat.mul_le_mul (by omega) h5
  calc d + ρ * roundFactor d ≤ 2 ^ d * 2 ^ (2 * d) + 2 ^ d * 2 ^ (2 * d) := by
        unfold roundFactor
        omega
    _ = 2 ^ (3 * d + 1) := by ring
    _ ≤ 2 ^ (2 * 4 ^ d) := Nat.pow_le_pow_right (by norm_num) h3

end B0169
