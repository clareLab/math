module

public import B0206.Defs.Couple
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0206.Mixed

open Real

theorem sqrt_two_le : √2 ≤ 1.41422 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem sqrt_three_le : √3 ≤ 1.73206 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

theorem sqrt_ten_le : √10 ≤ 3.16228 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  nlinarith [Real.sqrt_nonneg 10]

theorem one_lt_sqrt_two : 1 < √2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem two_rpow_half : (2 : ℝ) ^ (1 / 2 : ℝ) = √2 := (Real.sqrt_eq_rpow 2).symm

theorem two_rpow_neg_half : (2 : ℝ) ^ (-1 / 2 : ℝ) = (√2)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), two_rpow_half]

theorem inv_one_sub_inv_sqrt_two : (1 - (√2)⁻¹)⁻¹ = 2 + √2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 := one_lt_sqrt_two
  have hne : √2 ≠ 0 := by positivity
  rw [inv_eq_iff_eq_inv]
  field_simp
  nlinarith

theorem inv_sqrt_two_sub_one : (√2 - 1)⁻¹ = 1 + √2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 := one_lt_sqrt_two
  rw [inv_eq_iff_eq_inv]
  have hne : 1 + √2 ≠ 0 := by positivity
  field_simp
  nlinarith

theorem kappa_two : kappa 2 = 3 + 2 * √2 := by
  unfold kappa
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, two_rpow_neg_half, two_rpow_half,
    inv_one_sub_inv_sqrt_two, inv_sqrt_two_sub_one]
  ring

theorem cCirc_two : cCirc 2 = 2 * √10 * (2 + √2) := by
  unfold cCirc
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, two_rpow_neg_half, ← Real.sqrt_eq_rpow,
    div_eq_mul_inv, inv_one_sub_inv_sqrt_two]

theorem primal_critical_constant :
    3 * (2 * (1 + √2) + 4 * 4 * kappa 2 * √3) ≤ 500 := by
  rw [kappa_two]
  have h2 := sqrt_two_le
  have h3 := sqrt_three_le
  have h23 : √2 * √3 ≤ 1.41422 * 1.73206 :=
    mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by norm_num)
  nlinarith

theorem dual_critical_constant :
    3 * (2 * (1 + √2) + 4 * cCirc 2 * kappa 2 * √3) ≤ 2631 := by
  rw [kappa_two, cCirc_two]
  have h2 := sqrt_two_le
  have h3 := sqrt_three_le
  have h10 := sqrt_ten_le
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : 4 * (2 * √10 * (2 + √2)) * (3 + 2 * √2) * √3 =
      8 * (√10 * √3) * (10 + 7 * √2) := by
    have : (2 + √2) * (3 + 2 * √2) = 10 + 7 * √2 := by nlinarith
    calc 4 * (2 * √10 * (2 + √2)) * (3 + 2 * √2) * √3
        = 8 * (√10 * √3) * ((2 + √2) * (3 + 2 * √2)) := by ring
      _ = 8 * (√10 * √3) * (10 + 7 * √2) := by rw [this]
  rw [e]
  have ha : √10 * √3 ≤ 3.16228 * 1.73206 :=
    mul_le_mul h10 h3 (Real.sqrt_nonneg _) (by norm_num)
  have hb : 10 + 7 * √2 ≤ 19.89954 := by linarith
  have hab : (√10 * √3) * (10 + 7 * √2) ≤ (3.16228 * 1.73206) * 19.89954 :=
    mul_le_mul ha hb (by positivity) (by norm_num)
  nlinarith

theorem reverse_critical_constant : 3 * kappa 2 * 2631 ≤ 46100 := by
  rw [kappa_two]
  nlinarith [sqrt_two_le]

theorem one_le_logb_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.logb 2 ((n : ℝ) + 1) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem nat_log_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this
  linarith

theorem lt_two_pow_log_succ (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

theorem log_succ_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) + 1 ≤ 3 * Real.logb 2 ((n : ℝ) + 1) := by
  have h1 := one_le_logb_two hn
  have h2 := nat_log_le_logb hn
  push_cast
  linarith

theorem product_constant : (500 : ℝ) * 46100 ≤ 2.31e7 := by norm_num

end B0206.Mixed
