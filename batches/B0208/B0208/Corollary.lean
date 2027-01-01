module

public import B0208.Controlled.AlignedEntropy
public import B0208.Statements.Main
public import B0150.Cost.Family

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077
open scoped ComplexOrder

theorem posSemidef_one_sub_of_mem_unitaryGroup {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) : (1 - Vᴴ * V).PosSemidef := by
  have h : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
  rw [h, sub_self]
  exact PosSemidef.zero

theorem logb_two_natCast_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem le_sqrt_one_div_two_pow (k : ℕ) : 1 / (2 : ℝ) ^ k ≤ Real.sqrt (1 / 2 ^ k) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
  have h1 : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  calc 1 / (2 : ℝ) ^ k = Real.sqrt ((1 / 2 ^ k) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (1 / 2 ^ k) := Real.sqrt_le_sqrt (by nlinarith)

theorem sqrt_one_div_two_pow_le_one (k : ℕ) : Real.sqrt (1 / (2 : ℝ) ^ k) ≤ 1 := by
  calc Real.sqrt (1 / (2 : ℝ) ^ k) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    _ = 1 := Real.sqrt_one

theorem logb_one_div_tolerance_le (k : ℕ) :
    Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) ≤ k + 2 := by
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hs := le_sqrt_one_div_two_pow k
  have hs0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) := lt_of_lt_of_le (by positivity) hs
  have hle : 1 / (Real.sqrt (1 / 2 ^ k) / 3) ≤ (2 : ℝ) ^ (k + 2) := by
    rw [one_div_div, div_le_iff₀ hs0, pow_add]
    have e4 : (2 : ℝ) ^ k * 2 ^ 2 * (1 / 2 ^ k) = 4 := by
      rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, mul_one_div_cancel hpk.ne', mul_one]
      norm_num
    have : (3 : ℝ) ≤ 2 ^ k * 2 ^ 2 * (1 / 2 ^ k) := by
      rw [e4]
      norm_num
    calc (3 : ℝ) ≤ 2 ^ k * 2 ^ 2 * (1 / 2 ^ k) := this
      _ ≤ 2 ^ k * 2 ^ 2 * Real.sqrt (1 / 2 ^ k) := by gcongr
  calc Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) ≤ Real.logb 2 ((2 : ℝ) ^ (k + 2)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hle
    _ = k + 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        push_cast
        ring

theorem noAdditiveLogPrecisionBound : Statements.NoAdditiveLogPrecisionBound := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈400 * 384 * |C|⌉₊ + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hr : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hn : (2 ^ k) ^ 10 * (2 ^ k * 2 ^ k) + (2 ^ k) ^ 10 = (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) := by
    ring
  have hV := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hs1 := sqrt_one_div_two_pow_le_one k
  have hs0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) :=
    lt_of_lt_of_le (by positivity) (le_sqrt_one_div_two_pow k)
  have hε0 : 0 < Real.sqrt (1 / (2 : ℝ) ^ k) / 3 := by positivity
  have hε1 : Real.sqrt (1 / (2 : ℝ) ^ k) / 3 < 1 := by linarith
  obtain ⟨M, π, c, W, hW, herr, hcost⟩ :=
    hC (k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1)) (controlledUnitary k (determinantUnitary hn)) hV
      (Real.sqrt (1 / 2 ^ k) / 3) hε0 hε1
  have hlow := logb_cost_ge_of_controlledUnitary hr hn π c hW herr
  rw [logb_two_natCast_two_pow, Nat.cast_pow, Nat.cast_ofNat] at hlow
  have he0 := B0150.averageLeastChoiEntropy_nonneg two_pos hV
  have he25 : B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) ≤ 25 := by
    have h := averageLeastChoiEntropy_controlled_le hr le_rfl hn
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, div_self hpk.ne', mul_one] at h
    exact h
  have hX1 := B0150.mul_logb_two_add_div_le (k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1)) he0 he25
  have hkR : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hR2 : (2 : ℝ) ≤ 2 ^ k := by exact_mod_cast hr
  have hn14 : Real.logb 2 (2 + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ)) ≤ 14 * k := by
    have hR1 : (1 : ℝ) ≤ 2 ^ k := by linarith
    have h10 : ((2 : ℝ) ^ k) ^ 10 ≤ ((2 : ℝ) ^ k) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
    have h1 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 12 := by
      calc (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 1 := (pow_one _).symm
        _ ≤ ((2 : ℝ) ^ k) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
    have h14 : 4 * ((2 : ℝ) ^ k) ^ 12 ≤ ((2 : ℝ) ^ k) ^ 14 := by
      have e : ((2 : ℝ) ^ k) ^ 14 = ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ 12 := by ring
      rw [e]
      have : (4 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hpk.le 12)
    have hle : (2 : ℝ) + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 14 := by
      push_cast
      nlinarith
    calc Real.logb 2 (2 + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ)) ≤
          Real.logb 2 (((2 : ℝ) ^ k) ^ 14) := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
      _ = 14 * k := by
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
          push_cast
          ring
  have hε := logb_one_div_tolerance_le k
  have hX0 : 0 ≤ 1 + B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) *
      Real.logb 2 (2 + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) /
        B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn))) +
      Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) := by
    have h1 : 0 ≤ B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) *
        Real.logb 2 (2 + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) /
          B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn))) :=
      mul_nonneg he0 (Real.logb_nonneg one_lt_two (by
        have : (0 : ℝ) ≤ ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) /
            B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) :=
          div_nonneg (Nat.cast_nonneg _) he0
        linarith))
    have h2 : 0 ≤ Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) :=
      Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hCk : 400 * 384 * |C| < (k : ℝ) := by
    have := Nat.le_ceil (400 * 384 * |C|)
    rw [hkdef]
    push_cast
    linarith
  have h2k : 400 * 384 * |C| < (2 : ℝ) ^ k := lt_of_lt_of_le hCk hkR
  have hmul : 400 * 384 * |C| * k < (2 : ℝ) ^ k * k :=
    mul_lt_mul_of_pos_right h2k (by linarith)
  have hCX := mul_le_mul_of_nonneg_right (le_abs_self C) hX0
  have hX : 1 + B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn)) *
      Real.logb 2 (2 + ((k + (2 ^ k) ^ 10 * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) /
        B0150.averageLeastChoiEntropy (controlledUnitary k (determinantUnitary hn))) +
      Real.logb 2 (1 / (Real.sqrt (1 / 2 ^ k) / 3)) ≤ 356 * k := by
    linarith
  have hXC := mul_le_mul_of_nonneg_left hX (abs_nonneg C)
  have hCk0 : 0 ≤ |C| * k := mul_nonneg (abs_nonneg C) (by linarith)
  nlinarith [abs_nonneg C]

end B0208
