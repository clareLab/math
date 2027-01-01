module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0198.Moment.Arith

theorem two_le_loglog {X : ℕ} (hX : 2 ^ 16 ≤ X) : 2 ≤ Real.log (Real.log X) := by
  have hX' : (2 : ℝ) ^ 16 ≤ X := by exact_mod_cast hX
  have h1 : Real.log ((2 : ℝ) ^ 16) ≤ Real.log X := Real.log_le_log (by positivity) hX'
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_gt_d9
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp 2 < Real.log X := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h5 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [e]
    push_cast at h1
    nlinarith
  exact ((Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 2])).mpr h4).le

theorem exp_loglog {X : ℕ} (hX : 2 ≤ X) : Real.exp (Real.log (Real.log X)) = Real.log X := by
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  exact Real.exp_log (Real.log_pos hX')

theorem half_le_log_one_add {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y / 2 ≤ Real.log (1 + y) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + y by linarith)
  have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

theorem cell_bounds {Z ρ y : ℝ} (hZ : 0 < Z) (hρ : 1 < ρ) (hy : Z < y) :
    0 ≤ ⌊Real.log (y / Z) / Real.log ρ⌋ ∧
      Z * ρ ^ ⌊Real.log (y / Z) / Real.log ρ⌋ ≤ y ∧
      y < Z * ρ ^ (⌊Real.log (y / Z) / Real.log ρ⌋ + 1) := by
  set x := Real.log (y / Z) / Real.log ρ with hx
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have hρ0 : 0 < ρ := by linarith
  have hy0 : 0 < y := hZ.trans hy
  have hq : 0 < Real.log (y / Z) := Real.log_pos ((one_lt_div hZ).mpr hy)
  have hx0 : 0 < x := div_pos hq hl
  have hlogy : Real.log y = Real.log Z + x * Real.log ρ := by
    rw [hx, div_mul_cancel₀ _ hl.ne', Real.log_div hy0.ne' hZ.ne']
    ring
  refine ⟨Int.floor_nonneg.mpr hx0.le, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hy0, Real.log_mul hZ.ne' (by positivity),
      Real.log_zpow, hlogy]
    have := Int.floor_le x
    nlinarith
  · rw [← Real.log_lt_log_iff hy0 (by positivity), Real.log_mul hZ.ne' (by positivity),
      Real.log_zpow, hlogy]
    have := Int.lt_floor_add_one x
    push_cast
    nlinarith

theorem one_le_zpow_succ {Z ρ : ℝ} (hZ : 1 ≤ Z) (hρ : 1 ≤ ρ) {c : ℤ} (hc : 0 ≤ c) :
    1 ≤ Z * ρ ^ (c + 1) := by
  have h : 1 ≤ ρ ^ (c + 1) := one_le_zpow₀ hρ (by linarith)
  nlinarith

theorem cell_le_of_le {X Z ρ : ℝ} (hZ : 1 ≤ Z) (hρ : 1 < ρ) {c : ℤ}
    (h : Z * ρ ^ (c + 1) ≤ X) : ((c : ℝ) + 1) * Real.log ρ ≤ Real.log X := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ρ ^ (c + 1) ≤ X := le_trans (le_mul_of_one_le_left (by positivity) hZ) h
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_zpow] at h2
  push_cast at h2
  exact h2

end B0198.Moment.Arith
