module

public import B0162.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace B0162

open Finset

theorem reedMullerDim_le_exp {t d : ℕ} (hd : 1 ≤ d) (hdt : d ≤ t) :
    (reedMullerDim t d : ℝ) ≤ (Real.exp 1 * t / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set r : ℝ := d / t with hr
  have hr0 : 0 < r := div_pos hd0 ht0
  have hr1 : r ≤ 1 := (div_le_one ht0).2 (by exact_mod_cast hdt)
  have hR : (reedMullerDim t d : ℝ) = ∑ j ∈ range (d + 1), (t.choose j : ℝ) := by
    unfold reedMullerDim
    rw [min_eq_right hdt, Nat.cast_sum]
  have hrd : 0 < r ^ d := pow_pos hr0 d
  have h1 : ∑ j ∈ range (d + 1), (t.choose j : ℝ) ≤
      (∑ j ∈ range (d + 1), (t.choose j : ℝ) * r ^ j) / r ^ d := by
    rw [le_div_iff₀ hrd, sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 hj) (by positivity)
  have h2 : ∑ j ∈ range (d + 1), (t.choose j : ℝ) * r ^ j ≤
      ∑ j ∈ range (t + 1), (t.choose j : ℝ) * r ^ j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [mem_range] at hj ⊢; omega)
      fun j _ _ => by positivity
  have h3 : ∑ j ∈ range (t + 1), (t.choose j : ℝ) * r ^ j = (r + 1) ^ t := by
    rw [add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have h4 : (r + 1) ^ t ≤ Real.exp 1 ^ d := by
    calc (r + 1) ^ t ≤ Real.exp r ^ t :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) t
      _ = Real.exp 1 ^ d := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hr]
        have ht0' : (t : ℝ) ≠ 0 := ht0.ne'
        congr 1
        field_simp
  calc (reedMullerDim t d : ℝ) ≤ Real.exp 1 ^ d / r ^ d := by
        rw [hR]
        refine h1.trans ?_
        gcongr
        exact h2.trans (h3.trans_le h4)
    _ = (Real.exp 1 * t / d) ^ d := by
        have ht0' : (t : ℝ) ≠ 0 := ht0.ne'
        simp only [hr, div_pow, mul_pow]
        field_simp

theorem logb_two_le_sub_one {u : ℝ} (hu : 2 ≤ u) : Real.logb 2 u ≤ u - 1 := by
  have hl := Real.log_two_gt_d9
  have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have h2 : (0 : ℝ) ≤ (u - 2) * (Real.log 2 - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

theorem one_le_logb_two {u : ℝ} (hu : 2 ≤ u) : 1 ≤ Real.logb 2 u := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact hu

theorem reedMullerDim_ceil_bound (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    (reedMullerDim ⌈s + 32 * d * Real.logb 2 (2 + s / d)⌉₊ d : ℝ) ≤
        (34 * Real.exp 1 * (2 + s / d)) ^ d ∧
      (34 * Real.exp 1 * (2 + s / d)) ^ d ≤ (68 * Real.exp 1) ^ d * (1 + s) ^ d ∧
      Real.log 2 * d * (reedMullerDim ⌈s + 32 * d * Real.logb 2 (2 + s / d)⌉₊ d : ℝ) ^ 2 <
        (2 : ℝ) ^ ((⌈s + 32 * d * Real.logb 2 (2 + s / d)⌉₊ : ℝ) - s) := by
  set u : ℝ := 2 + s / d with hu
  set L : ℝ := Real.logb 2 u with hL
  set t : ℕ := ⌈s + 32 * d * L⌉₊ with ht
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 ≤ s / d := by positivity
  have hu2 : 2 ≤ u := by linarith
  have hL1 : 1 ≤ L := one_le_logb_two hu2
  have hLu : L ≤ u - 1 := logb_two_le_sub_one hu2
  have ht1 : s + 32 * d * L ≤ t := Nat.le_ceil _
  have hdL : (0 : ℝ) ≤ d * (L - 1) := mul_nonneg (by linarith) (by linarith)
  have ht2 : (t : ℝ) < s + 32 * d * L + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hdt : d ≤ t := by
    have : (d : ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have htd : (t : ℝ) / d ≤ 34 * u := by
    rw [div_le_iff₀ (by linarith)]
    have : s = (u - 2) * d := by
      rw [hu, add_sub_cancel_left, div_mul_cancel₀ s (by positivity)]
    have : (d : ℝ) * L ≤ d * (u - 1) := mul_le_mul_of_nonneg_left hLu (by linarith)
    nlinarith
  have hR : (reedMullerDim t d : ℝ) ≤ (34 * Real.exp 1 * u) ^ d := by
    refine (reedMullerDim_le_exp hd hdt).trans (pow_le_pow_left₀ (by positivity) ?_ d)
    rw [mul_div_assoc]
    calc Real.exp 1 * (t / d) ≤ Real.exp 1 * (34 * u) := by gcongr
      _ = 34 * Real.exp 1 * u := by ring
  have hR0 : (0 : ℝ) ≤ reedMullerDim t d := by positivity
  refine ⟨hR, ?_, ?_⟩
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : s / d ≤ s := div_le_self hs hd0
    nlinarith [mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ 2 + 2 * s - u)]
  · have hpow : (2 : ℝ) ^ (32 * d * L) = u ^ (32 * d) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith)]
      rw [← Real.rpow_natCast]
      norm_cast
    have hge : u ^ (32 * d) ≤ (2 : ℝ) ^ ((t : ℝ) - s) := by
      rw [← hpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hdpow : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 2 * (34 * Real.exp 1 * u) ^ 2 < u ^ 32 := by
      have hu30 : (2 : ℝ) ^ 30 ≤ u ^ 30 := pow_le_pow_left₀ (by norm_num) hu2 30
      have hu2' : (0 : ℝ) < u ^ 2 := by positivity
      have : 2 * (34 * Real.exp 1) ^ 2 < (2 : ℝ) ^ 30 := by nlinarith [he, he0]
      calc 2 * (34 * Real.exp 1 * u) ^ 2 = 2 * (34 * Real.exp 1) ^ 2 * u ^ 2 := by ring
        _ < 2 ^ 30 * u ^ 2 := by gcongr
        _ ≤ u ^ 30 * u ^ 2 := by gcongr
        _ = u ^ 32 := by ring
    calc Real.log 2 * d * (reedMullerDim t d : ℝ) ^ 2 ≤
          1 * 2 ^ d * ((34 * Real.exp 1 * u) ^ d) ^ 2 := by
          gcongr
      _ = (2 * (34 * Real.exp 1 * u) ^ 2) ^ d := by
          rw [one_mul, ← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
      _ < (u ^ 32) ^ d := pow_lt_pow_left₀ hbase (by positivity) (by omega)
      _ = u ^ (32 * d) := by rw [← pow_mul]
      _ ≤ _ := hge

end B0162
