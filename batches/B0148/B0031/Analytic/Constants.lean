module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

namespace B0031

noncomputable section

theorem log3_sq_le : Real.log 3 ^ 2 / 4 ≤ 31 / 100 := by
  have h1 := Real.log_three_lt_d9
  have h0 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  nlinarith

theorem eps_lt : 9 / 1000 * (1 / 1000000) / Real.pi < 3 / 1000000000 := by
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

theorem arg_moebius_slope_ge : (9 : ℝ) / 4000 ≤ 4 * (9 / 1000) * 65520 * (1 - 4 * Real.pi / 500) *
    (1 - (4 * Real.pi / 500) ^ 2 / 6) /
    ((15 + 8 * Real.pi / 500 + 1 / 1000000) * (65535 + 8 * Real.pi / 500 + 1 / 1000000)) := by
  have hp := Real.pi_lt_d4
  have hy : 4 * Real.pi / 500 ≤ 0.0251328 := by linarith
  have hy0 : 0 ≤ 4 * Real.pi / 500 := by positivity
  have hsq : (4 * Real.pi / 500) ^ 2 ≤ 0.0251328 ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have hnum : (4 * (9 / 1000) * 65520 : ℝ) * (1 - 0.0251328) * (1 - 0.0251328 ^ 2 / 6) ≤
      4 * (9 / 1000) * 65520 * (1 - 4 * Real.pi / 500) * (1 - (4 * Real.pi / 500) ^ 2 / 6) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
      (by norm_num) (mul_nonneg (by norm_num) (by linarith))
  have hden : (15 + 8 * Real.pi / 500 + 1 / 1000000) * (65535 + 8 * Real.pi / 500 + 1 / 1000000) ≤
      (15 + 0.0502656 + 1 / 1000000) * (65535 + 0.0502656 + 1 / 1000000) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc (9 : ℝ) / 4000 *
        ((15 + 8 * Real.pi / 500 + 1 / 1000000) * (65535 + 8 * Real.pi / 500 + 1 / 1000000)) ≤
        9 / 4000 * ((15 + 0.0502656 + 1 / 1000000) * (65535 + 0.0502656 + 1 / 1000000)) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    _ ≤ (4 * (9 / 1000) * 65520 : ℝ) * (1 - 0.0251328) * (1 - 0.0251328 ^ 2 / 6) := by norm_num
    _ ≤ _ := hnum

theorem disc_exponent_ge :
    (1 : ℝ) / 4000000 ≤ 63 / 200000000 - 9 / 1000 * (1 / 1000000) / Real.pi := by
  have h := eps_lt
  linarith

end

end B0031
