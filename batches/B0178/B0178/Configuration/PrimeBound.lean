module

public import B0178.Configuration.Prism
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0178

theorem chainKinds_length_le (n : ℕ) : (chainKinds n).length ≤ 2 * Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [chainKinds]
    split_ifs with h
    · simp
    all_goals
      have hh := ih (n / 2) (by omega)
      rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega : 2 ≤ n)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem pow_seven_le_two_pow (k : ℕ) (hk : 12 ≤ k) :
    k ^ 7 ≤ 645120 * 2 ^ k := by
  calc
    k ^ 7 ≤ (2 * (k + 1 - 7)) ^ 7 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 7 * (k + 1 - 7) ^ 7 := mul_pow _ _ _
    _ ≤ 2 ^ 7 * k.descFactorial 7 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2 ^ 7 * (Nat.factorial 7 * k.choose 7) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2 ^ 7 * (Nat.factorial 7 * 2 ^ k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    _ = 645120 * 2 ^ k := by rw [← mul_assoc]; rfl

theorem mul_pow_six_lt_two_pow (c k : ℕ) (hk : 12 ≤ k) (hc : 645120 * c < k) :
    c * k ^ 6 < 2 ^ k := by
  apply lt_of_mul_lt_mul_left _ (by decide : 0 ≤ (645120 : ℕ))
  rw [← mul_assoc]
  calc
    _ < k * k ^ 6 := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = k ^ 7 := (pow_succ' _ 6).symm
    _ ≤ _ := pow_seven_le_two_pow k hk

theorem mul_sqrt_add_one_lt {h n : ℕ} (hh : 0 < h) (hn : 9 * h ^ 6 ≤ n) :
    h ^ 3 * (n.sqrt + 1) < n := by
  have hs : 3 * h ^ 3 ≤ n.sqrt :=
    Nat.le_sqrt'.mpr (by rw [show (3 * h ^ 3) ^ 2 = 9 * h ^ 6 by ring]; exact hn)
  have hp : 0 < h ^ 3 := by positivity
  calc
    h ^ 3 * (n.sqrt + 1) ≤ h ^ 3 * (2 * n.sqrt) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (2 * h ^ 3) * n.sqrt := by ring
    _ < n.sqrt * n.sqrt := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ n := Nat.sqrt_le n

theorem exists_prime_chain_bound (c b : ℕ) (hc : 0 < c) :
    ∃ l : ℕ, l.Prime ∧ b < l ∧
      (c * ((chainKinds l).length + 1)) ^ 3 * ((l - 1).sqrt + 1) < l - 1 := by
  let d := 9 * (3 * c) ^ 6
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (max (b + 1) (2 ^ (12 + 645120 * d)))
  have hb : b + 1 ≤ l := (le_max_left _ _).trans hl
  have hk := Nat.le_log_of_pow_le Nat.one_lt_two ((le_max_right _ _).trans hl)
  let k := Nat.log 2 l
  have hk' : 12 + 645120 * d ≤ k := hk
  have h₁ := mul_pow_six_lt_two_pow d k (by omega) (by omega)
  have h₂ : d * k ^ 6 < l := h₁.trans_le (Nat.pow_log_le_self _ hp.ne_zero)
  refine ⟨l, hp, hb, mul_sqrt_add_one_lt (by positivity) ?_⟩
  have h₃ : (chainKinds l).length ≤ 2 * k := chainKinds_length_le _
  calc
    _ ≤ 9 * (c * (3 * k)) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
    _ = d * k ^ 6 := by unfold d; ring
    _ ≤ l - 1 := by omega

end B0178
