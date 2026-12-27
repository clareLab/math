module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

@[expose] public section

namespace B0142

open Real Finset InformationTheory

theorem abs_exp_sub_sum_le (x : ℝ) (n : ℕ) :
    |exp x - ∑ m ∈ range n, x ^ m / m.factorial| ≤ |x| ^ n * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  have e : Complex.exp (x : ℂ) - ∑ m ∈ range n, (x : ℂ) ^ m / m.factorial =
      ((exp x - ∑ m ∈ range n, x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

theorem abs_exp_sub_one_sub_le (x : ℝ) : |exp x - 1 - x| ≤ x ^ 2 * exp |x| := by
  have h := abs_exp_sub_sum_le x 2
  have e : ∑ m ∈ range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [e, sq_abs] at h
  rw [show exp x - 1 - x = exp x - (1 + x) by ring]
  exact h

theorem abs_exp_sub_taylor_le (x : ℝ) :
    |exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 * exp |x| := by
  have h := abs_exp_sub_sum_le x 3
  have e : ∑ m ∈ range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [e] at h
  rw [show exp x - 1 - x - x ^ 2 / 2 = exp x - (1 + x + x ^ 2 / 2) by ring]
  exact h

theorem klFun_le_sq {s : ℝ} (hs : 0 ≤ s) : klFun s ≤ (s - 1) ^ 2 := by
  rw [klFun_apply]
  rcases hs.lt_or_eq with hs | hs
  · have h := log_le_sub_one_of_pos hs
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  · rw [← hs]
    simp

theorem sub_one_sub_log_le_sq {s : ℝ} (hs : 1 / 2 ≤ s) : s - 1 - log s ≤ 2 * (s - 1) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.2 hs0)
  rw [log_inv] at h
  have e : (s - 1 + (s⁻¹ - 1)) * s = (s - 1) ^ 2 := by
    linear_combination inv_mul_cancel₀ hs0.ne'
  have h4 : (s - 1) ^ 2 ≤ 2 * (s - 1) ^ 2 * s := by
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ 2 * s - 1)]
  have h5 : s - 1 + (s⁻¹ - 1) ≤ 2 * (s - 1) ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hs0]
  linarith

theorem abs_log_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 - x) + x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (by linarith : |x| < 1) 2
  have e : ∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    ring
  have h3 : |x| ^ (2 + 1) = |x| ^ 3 := by norm_num
  rw [e, h3] at h
  have h1 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - |x|) by linarith)
      (pow_nonneg (abs_nonneg x) 3)]
  rw [show log (1 - x) + x + x ^ 2 / 2 = x + x ^ 2 / 2 + log (1 - x) by ring]
  exact h.trans h1

theorem abs_sub_one_sub_log_sub_le {s : ℝ} (hs : |s - 1| ≤ 1 / 2) :
    |s - 1 - log s - (s - 1) ^ 2 / 2| ≤ 2 * |s - 1| ^ 3 := by
  have h := abs_log_one_sub_le (x := 1 - s) (by rwa [abs_sub_comm])
  rw [sub_sub_cancel] at h
  rw [abs_sub_comm s 1]
  calc |s - 1 - log s - (s - 1) ^ 2 / 2| = |log s + (1 - s) + (1 - s) ^ 2 / 2| := by
        rw [← abs_neg]
        congr 1
        ring
    _ ≤ 2 * |1 - s| ^ 3 := h

theorem abs_klFun_sub_le {s : ℝ} (hs : |s - 1| ≤ 1 / 2) :
    |klFun s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3 := by
  have h := abs_log_one_sub_le (x := 1 - s) (by rwa [abs_sub_comm])
  rw [sub_sub_cancel] at h
  set r := log s + (1 - s) + (1 - s) ^ 2 / 2 with hr
  have e : klFun s - (s - 1) ^ 2 / 2 = (1 - s) ^ 3 / 2 + s * r := by
    rw [klFun_apply, hr]
    ring
  have hs0 : 0 ≤ s := by
    have := (abs_le.1 hs).1
    linarith
  have hs2 : s ≤ 3 / 2 := by
    have := (abs_le.1 hs).2
    linarith
  rw [e, abs_sub_comm s 1]
  calc |(1 - s) ^ 3 / 2 + s * r| ≤ |(1 - s) ^ 3 / 2| + |s * r| := abs_add_le _ _
    _ = |1 - s| ^ 3 / 2 + s * |r| := by rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hs0]; norm_num
    _ ≤ |1 - s| ^ 3 / 2 + 3 / 2 * (2 * |1 - s| ^ 3) := by
        gcongr
    _ ≤ 4 * |1 - s| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg (1 - s)) 3]

end B0142
