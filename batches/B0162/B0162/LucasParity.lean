module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import B0162.AlgebraicNormalForm

@[expose] public section

namespace B0162

open Finset

theorem choose_two_pow_modEq (a m : ℕ) : m.choose (2 ^ a) ≡ m / 2 ^ a [MOD 2] := by
  have := Fact.mk Nat.prime_two
  induction a generalizing m with
  | zero => simpa using Nat.ModEq.refl m
  | succ a ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := 2 ^ (a + 1))
      (p := 2)
    have e1 : 2 ^ (a + 1) % 2 = 0 := by rw [pow_succ, Nat.mul_mod_left]
    have e2 : 2 ^ (a + 1) / 2 = 2 ^ a := by rw [pow_succ, Nat.mul_div_cancel _ two_pos]
    have e3 : m / 2 / 2 ^ a = m / 2 ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e1, e2, Nat.choose_zero_right, one_mul] at h
    rw [← e3]
    exact h.trans (ih (m / 2))

theorem choose_two_pow_sub_one_mod_two (a m : ℕ) :
    m.choose (2 ^ a - 1) % 2 = if m % 2 ^ a = 2 ^ a - 1 then 1 else 0 := by
  have := Fact.mk Nat.prime_two
  induction a generalizing m with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    have hp : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
    have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m)
      (k := 2 ^ (a + 1) - 1) (p := 2)
    have e1 : (2 ^ (a + 1) - 1) % 2 = 1 := by omega
    have e2 : (2 ^ (a + 1) - 1) / 2 = 2 ^ a - 1 := by omega
    rw [e1, e2, Nat.choose_one_right] at h
    unfold Nat.ModEq at h
    rw [h, Nat.mul_mod, ih (m / 2), Nat.mod_mod]
    have hmod : m % 2 ^ (a + 1) = m % 2 + 2 * (m / 2 % 2 ^ a) := by rw [hp, Nat.mod_mul]
    have h2 : m % 2 < 2 := Nat.mod_lt _ two_pos
    have h3 : m / 2 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by omega)
    rw [hmod]
    by_cases h4 : m / 2 % 2 ^ a = 2 ^ a - 1
    · rw [ite_eq_left h4]
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h6 | h6
      · have hc : ¬ m % 2 + 2 * (m / 2 % 2 ^ a) = 2 ^ (a + 1) - 1 := by omega
        rw [ite_eq_right hc]
        simp [h6]
      · have hc : m % 2 + 2 * (m / 2 % 2 ^ a) = 2 ^ (a + 1) - 1 := by omega
        rw [ite_eq_left hc]
        simp [h6]
    · have hc : ¬ m % 2 + 2 * (m / 2 % 2 ^ a) = 2 ^ (a + 1) - 1 := by omega
      rw [ite_eq_right h4, ite_eq_right hc]
      simp

theorem cast_choose_two_pow (a m : ℕ) :
    ((m.choose (2 ^ a) : ℕ) : ZMod 2) = ((m / 2 ^ a : ℕ) : ZMod 2) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (choose_two_pow_modEq a m)

theorem cast_choose_two_pow_sub_one (a m : ℕ) :
    ((m.choose (2 ^ a - 1) : ℕ) : ZMod 2) = if m % 2 ^ a = 2 ^ a - 1 then 1 else 0 := by
  rw [← ZMod.natCast_mod, choose_two_pow_sub_one_mod_two]
  split_ifs <;> simp

theorem cast_choose_diagonal_sub_one (a : ℕ) :
    (((2 * 2 ^ a - 1).choose (2 ^ a - 1) : ℕ) : ZMod 2) = 1 := by
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h : (2 * 2 ^ a - 1) % 2 ^ a = 2 ^ a - 1 := by
    rw [show 2 * 2 ^ a - 1 = (2 ^ a - 1) + 2 ^ a * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [cast_choose_two_pow_sub_one, ite_eq_left h]

theorem cast_choose_sub_one_eq_zero (a m : ℕ) (hm : m + 2 ≤ 2 * 2 ^ a) (hne : m ≠ 2 ^ a - 1) :
    ((m.choose (2 ^ a - 1) : ℕ) : ZMod 2) = 0 := by
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [cast_choose_two_pow_sub_one, ite_eq_right]
  intro h
  by_cases hlt : m < 2 ^ a
  · rw [Nat.mod_eq_of_lt hlt] at h
    exact hne h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem cast_choose_diagonal (a : ℕ) : (((2 * 2 ^ a - 1).choose (2 ^ a) : ℕ) : ZMod 2) = 1 := by
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [cast_choose_two_pow]
  have : (2 * 2 ^ a - 1) / 2 ^ a = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this, Nat.cast_one]

theorem cast_choose_of_mod (a m b : ℕ) (_hb : b ≤ 1) (h : m % (2 * 2 ^ a) = 2 ^ a * b) :
    ((m.choose (2 ^ a) : ℕ) : ZMod 2) = b := by
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  rw [cast_choose_two_pow, ← ZMod.natCast_mod (m / 2 ^ a), ← Nat.mod_mul_right_div_self,
    mul_comm (2 ^ a) 2, h, Nat.mul_div_cancel_left _ hpos]

theorem zmod_two_val_le_one (x : ZMod 2) : x.val ≤ 1 := by
  revert x; decide

theorem choose_linear_mem {J : Type*} [DecidableEq J] (c : J → ℕ) (s : Finset J) :
    ∀ c₀ j : ℕ, (fun x : J → ZMod 2 =>
      (((c₀ + ∑ i ∈ s, c i * (x i).val).choose j : ℕ) : ZMod 2)) ∈ reedMuller J j := by
  induction s using Finset.induction_on with
  | empty =>
    intro c₀ j
    simpa using const_mem (J := J) j (((c₀.choose j : ℕ) : ZMod 2))
  | insert a s ha ih =>
    intro c₀ j
    have e : (fun x : J → ZMod 2 =>
        (((c₀ + ∑ i ∈ insert a s, c i * (x i).val).choose j : ℕ) : ZMod 2)) =
        ∑ p ∈ antidiagonal j, (fun x : J → ZMod 2 =>
          (((c a * (x a).val).choose p.1 : ℕ) : ZMod 2)) * (fun x : J → ZMod 2 =>
          (((c₀ + ∑ i ∈ s, c i * (x i).val).choose p.2 : ℕ) : ZMod 2)) := by
      funext x
      rw [Finset.sum_apply, sum_insert ha, show c₀ + (c a * (x a).val + ∑ i ∈ s, c i * (x i).val)
        = c a * (x a).val + (c₀ + ∑ i ∈ s, c i * (x i).val) by ring, Nat.add_choose_eq]
      push_cast
      rfl
    rw [e]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' : p.1 + p.2 = j := mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h1
    · have hf : (fun x : J → ZMod 2 => (((c a * (x a).val).choose p.1 : ℕ) : ZMod 2)) =
          fun _ => 1 := by
        funext x
        simp [h0]
      rw [hf]
      refine reedMuller_mono (by omega) (mul_mem (const_mem 0 1) (ih c₀ p.2))
    · have hf : (fun x : J → ZMod 2 => (((c a * (x a).val).choose p.1 : ℕ) : ZMod 2)) =
          (((c a).choose p.1 : ℕ) : ZMod 2) • fun x : J → ZMod 2 => x a := by
        funext x
        rcases zmod_two_cases (x a) with hx | hx
        · simp [hx, Nat.choose_eq_zero_of_lt h1]
        · have hv : (x a).val = 1 := by rw [hx]; rfl
          rw [hv]
          simp [hx]
      rw [hf]
      exact reedMuller_mono (by omega)
        (mul_mem (Submodule.smul_mem _ _ (coordinate_mem a)) (ih c₀ p.2))

end B0162
