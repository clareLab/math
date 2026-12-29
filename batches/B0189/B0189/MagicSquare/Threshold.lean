module

public import B0189.MagicSquare.Overlap
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0189.MagicSquare

theorem exp_lower : Real.exp 32 ≥ 4000000000000 := by
  have he : (5 : ℝ) / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (4000000000000 : ℝ) ≤ (5 / 2 : ℝ) ^ 32 := by norm_num
    _ ≤ Real.exp 1 ^ 32 := by gcongr
    _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num

theorem threshold {a : ℝ} (ha : 32000001 ≤ a) :
    1 - 1 / 1000000 ≤ ((1 / 2000000 : ℝ) ^ 2) ^ (a - 1)⁻¹ := by
  have h : 0 < a - 1 := by linarith
  have hb : Real.exp (-32) ≤ (1 / 2000000 : ℝ) ^ 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [exp_lower]
  have hc : 32 * (a - 1)⁻¹ ≤ 1 / 1000000 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h]
    linarith
  calc
    _ ≤ -32 * (a - 1)⁻¹ + 1 := by linarith
    _ ≤ Real.exp (-32 * (a - 1)⁻¹) := Real.add_one_le_exp _
    _ = (Real.exp (-32)) ^ (a - 1)⁻¹ := by rw [Real.exp_mul]
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hb (by positivity)

end B0189.MagicSquare
