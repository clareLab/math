module

public import SelbergOrthogonality.Interpolation.JPoint
public import SelbergOrthogonality.Interpolation.UTail

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

theorem sum_rpow_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (m : ℝ) ^ (η - 1) ≤ (N : ℝ) ^ η / η := by
  induction N with
  | zero => simp [zero_rpow hη0.ne']
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    set t : ℝ := ((N + 1 : ℕ) : ℝ) with ht
    have ht1 : 1 ≤ t := by rw [ht]; exact_mod_cast (by omega : 1 ≤ N + 1)
    have ht0 : 0 < t := by linarith
    have hN : (N : ℝ) = t * (1 + (-(1 / t))) := by
      rw [ht]; push_cast; field_simp; ring
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / t))
      (by rw [neg_le_neg_iff, div_le_one ht0]; exact ht1) hη0.le hη1
    have hpos : 0 ≤ 1 + -(1 / t) := by
      have : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
      linarith
    have e1 : (N : ℝ) ^ η = t ^ η * (1 + -(1 / t)) ^ η := by
      rw [hN, mul_rpow ht0.le hpos]
    have e2 : t ^ (η - 1) = t ^ η / t := by rw [rpow_sub_one ht0.ne']
    have htη : 0 < t ^ η := rpow_pos_of_pos ht0 η
    have key : (N : ℝ) ^ η ≤ t ^ η - η * t ^ (η - 1) := by
      rw [e1, e2]
      calc t ^ η * (1 + -(1 / t)) ^ η ≤ t ^ η * (1 + η * -(1 / t)) :=
            mul_le_mul_of_nonneg_left hb htη.le
        _ = t ^ η - η * (t ^ η / t) := by field_simp; ring
    have : (N : ℝ) ^ η / η + t ^ (η - 1) ≤ t ^ η / η := by
      rw [div_add' _ _ _ hη0.ne', div_le_div_iff_of_pos_right hη0]
      linarith
    calc ∑ m ∈ Icc 1 N, (m : ℝ) ^ (η - 1) + ((N + 1 : ℕ) : ℝ) ^ (η - 1)
        ≤ (N : ℝ) ^ η / η + t ^ (η - 1) := by rw [← ht]; linarith
      _ ≤ t ^ η / η := this

theorem lint_half {a c Y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hY : 0 < Y) :
    ∫⁻ x in Ioo 0 Y, ENNReal.ofReal (a * x ^ (-(1 / 2) : ℝ) + c) ≤
      ENNReal.ofReal (2 * a * √Y + c * Y) := by
  have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 Y :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint2 : IntervalIntegrable (fun x : ℝ => a * x ^ (-(1 / 2) : ℝ) + c) volume 0 Y :=
    (hint1.const_mul a).add intervalIntegrable_const
  have hint : IntegrableOn (fun x : ℝ => a * x ^ (-(1 / 2) : ℝ) + c) (Ioc 0 Y) := hint2.1
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have := rpow_nonneg hx.1.le (-(1 / 2) : ℝ)
    show 0 ≤ a * x ^ (-(1 / 2) : ℝ) + c
    positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le hY.le, intervalIntegral.integral_add (hint1.const_mul a)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    intervalIntegral.integral_const, zero_rpow (by norm_num), sub_zero, sub_zero, smul_eq_mul,
    Real.sqrt_eq_rpow]
  norm_num
  ring

end Selberg.Interpolation
