module

public import B0115.TranslateBound
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0115

open B0057 Finset
open scoped BigOperators Nat

theorem pow_mul_rpow_neg_le {p E n : ℕ} (hp : 1 ≤ p) (hE : 4 * (E : ℝ) ≤ n) :
    (p : ℝ) ^ E * (p : ℝ) ^ (-(n : ℝ) / 2) ≤ (p : ℝ) ^ (-(n : ℝ) / 4) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)

theorem exists_lower_threshold {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
      (M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
        4 * ((D * (M + 1) ^ (k - 1) : ℕ) : ℝ) ≤ n := by
  set j := k - 1 with hj
  have hj1 : 1 ≤ j := by omega
  refine ⟨1 / (8 * ((D : ℝ) + 1)), by positivity, 4 * (D + 1), fun n M hn hM => ?_⟩
  have hn' : 4 * ((D : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hD : (D : ℝ) ≤ D + 1 := by linarith
  have key : ((M : ℝ) + 1) ^ j * (4 * ((D : ℝ) + 1)) ≤ n := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      rw [Nat.cast_zero, zero_add, one_pow, one_mul]
      exact hn'
    · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hpos
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      set r := (n : ℝ) ^ (1 / (j : ℝ)) with hr
      have hr0 : 0 ≤ r := Real.rpow_nonneg hn0 _
      have hrj : r ^ j = n := by
        rw [hr, one_div]
        exact Real.rpow_inv_natCast_pow hn0 (by omega)
      set c := 1 / (8 * ((D : ℝ) + 1)) with hc
      have hc0 : 0 ≤ 2 * c := by positivity
      have hc1 : 2 * c ≤ 1 := by
        rw [hc]
        rw [mul_one_div, div_le_one (by positivity)]
        have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        linarith
      have h2 : (M : ℝ) + 1 ≤ 2 * c * r := by nlinarith
      calc ((M : ℝ) + 1) ^ j * (4 * ((D : ℝ) + 1))
          ≤ (2 * c * r) ^ j * (4 * ((D : ℝ) + 1)) := by gcongr
        _ = (2 * c) ^ j * n * (4 * ((D : ℝ) + 1)) := by rw [mul_pow, hrj]
        _ ≤ (2 * c) * n * (4 * ((D : ℝ) + 1)) := by
            gcongr
            exact pow_le_of_le_one hc0 hc1 (by omega)
        _ = n := by
            rw [hc]
            field_simp
            ring
  have hY0 : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ j := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hD hY0]

theorem cast_le_choose_add {m j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) :
    x ^ j ≤ (j ! : ℝ) * ((m + j).choose j : ℕ) := by
  have h := Nat.pow_le_choose (α := ℝ) j (m + j)
  rw [show m + j + 1 - j = m + 1 by omega, div_le_iff₀ (by positivity)] at h
  calc x ^ j ≤ (m : ℝ) ^ j := pow_le_pow_left₀ hx hxm j
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ j := by
        gcongr
        linarith
    _ ≤ _ := by rw [mul_comm]; exact_mod_cast h

theorem exists_upper_threshold {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : 3 ≤ k) (A : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
      C₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ M →
        ∃ M₀ : ℕ, 1 ≤ M₀ ∧ M₀ ≤ M ∧
          (M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
              (p : ℝ) ^ (A * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1)) ≤
            (p : ℝ) ^ (-(n : ℝ) / 4) := by
  set j := k - 1 with hj
  have hj2 : 2 ≤ j := by omega
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  set B : ℝ := (j ! : ℝ) * (A + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set C₀ : ℝ := B ^ (1 / (j : ℝ)) + j + 2 with hC₀
  have hb0 : 0 ≤ B ^ (1 / (j : ℝ)) := Real.rpow_nonneg hB0 _
  have hC0 : 0 < C₀ := by positivity
  refine ⟨C₀, hC0, max 1 ⌈(4 * C₀ + 2) ^ 2⌉₊, fun n M hn hM => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hnsq : (4 * C₀ + 2) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  set t := (n : ℝ) ^ (1 / (j : ℝ)) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by positivity)
  set x := (B * n) ^ (1 / (j : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hxt : x = B ^ (1 / (j : ℝ)) * t := Real.mul_rpow hB0 hn0
  have hxj : x ^ j = B * n := by
    rw [hx, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  set m := ⌈x⌉₊ with hm
  have hxm : x ≤ m := Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = m + j + 1 := ⟨_, rfl⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hbound : (M₀ : ℝ) ≤ C₀ * t := by
    rw [hM₀, hC₀]
    push_cast
    linarith [hmx, hxt, mul_le_mul_of_nonneg_left ht1 (show (0 : ℝ) ≤ j + 2 by linarith)]
  refine ⟨M₀, by omega, by exact_mod_cast hbound.trans hM, ?_⟩
  have hchoose : (M₀ - 1).choose j = (m + j).choose j := by
    rw [hM₀, Nat.add_sub_cancel]
  rw [hchoose]
  have hC : (A + 1) * n ≤ (m + j).choose j := by
    have h := cast_le_choose_add (j := j) hx0 hxm
    rw [hxj, hB] at h
    have hfac : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    have h' : ((A : ℝ) + 1) * n ≤ ((m + j).choose j : ℕ) :=
      le_of_mul_le_mul_left (by linarith [h]) hfac
    exact_mod_cast h'
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hsecond : (p : ℝ) ^ (A * n) / (p : ℝ) ^ ((m + j).choose j) ≤ 1 / (p : ℝ) ^ n := by
    rw [div_le_div_iff₀ (by positivity) hpn, one_mul, ← pow_add]
    exact pow_le_pow_right₀ hp1 (by linarith [hC])
  have hfirst : (M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n ≤
      (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀ / (p : ℝ) ^ n := by
    gcongr
    exact_mod_cast le_pow_self_of_two_le hp M₀
  have hone : (1 : ℝ) ≤ (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀ := by
    have := one_le_pow₀ (n := M₀) hp1
    exact one_le_mul_of_one_le_of_one_le this this
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀ / (p : ℝ) ^ n + 1 / (p : ℝ) ^ n ≤
      (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀ * p / (p : ℝ) ^ n := by
    rw [← add_div]
    gcongr
    linarith [mul_le_mul_of_nonneg_left hp2
      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀), hone]
  have e : (p : ℝ) ^ (2 * M₀ + 1) = (p : ℝ) ^ M₀ * (p : ℝ) ^ M₀ * p := by ring
  have hsum : (M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
      (p : ℝ) ^ (A * n) / (p : ℝ) ^ ((m + j).choose j) ≤
      (p : ℝ) ^ (2 * M₀ + 1) / (p : ℝ) ^ n := by
    rw [e]
    linarith
  refine hsum.trans ?_
  have hts : t ≤ (n : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [ht]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (one_div_le_one_div_of_le (by norm_num) hjR)
  set s := (n : ℝ) ^ (1 / (2 : ℝ)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hn0 _
  have hs2 : s ^ 2 = n := by
    rw [hs, one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow hn0 (n := 2) (by norm_num)
  have hsC : 4 * C₀ + 2 ≤ s := by
    by_contra hlt
    have hlt' := mul_self_lt_mul_self hs0 (not_le.1 hlt)
    rw [← sq, ← sq] at hlt'
    linarith
  have hMs : (M₀ : ℝ) ≤ C₀ * s := hbound.trans (mul_le_mul_of_nonneg_left hts hC0.le)
  have hss : s * (4 * C₀ + 2) ≤ s * s := mul_le_mul_of_nonneg_left hsC hs0
  have hs2' : s * s = n := by rw [← sq]; exact hs2
  have hCs : 0 ≤ C₀ * s := mul_nonneg hC0.le hs0
  have hexp : ((2 * M₀ + 1 : ℕ) : ℝ) - n ≤ -(n : ℝ) / 4 := by
    push_cast
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hp0]
  exact Real.rpow_le_rpow_of_exponent_le hp1 hexp

end B0115
