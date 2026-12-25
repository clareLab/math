module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

noncomputable section
open Real Finset

namespace Selberg

private theorem dyadic_rpow_pow (b : ℝ) (n : ℕ) : ((2:ℝ)^n)^b = ((2:ℝ)^b)^n := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  rw [← rpow_natCast, ← rpow_mul h₂, mul_comm, rpow_mul_natCast h₂]

theorem dyadic_sum_through {b T : ℝ} (hb : 0 < b) (N : ℕ) (hT : (2:ℝ)^N ≤ T) :
    ∑ n ∈ range (N+1), ((2:ℝ)^n)^b ≤ (2:ℝ)^b / ((2:ℝ)^b-1) * T^b := by
  let r : ℝ := (2:ℝ)^b
  have hr : 1 < r := one_lt_rpow one_lt_two hb
  simp only [dyadic_rpow_pow]
  calc
    _ = (r^(N+1)-1)/(r-1) := geom_sum_eq hr.ne' _
    _ ≤ (r*r^N)/(r-1) := by rw [pow_succ']; gcongr; linarith
    _ = r/(r-1) * ((2:ℝ)^N)^b := by rw [dyadic_rpow_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hT hb.le)
      exact div_nonneg (zero_le_one.trans hr.le) (sub_nonneg.mpr hr.le)

theorem dyadic_sum_from {b T : ℝ} (hb : b < 0) (hT : 0 < T) (N : ℕ)
    (hNT : T ≤ (2:ℝ)^N) :
    Summable (fun n : ℕ => ((2:ℝ)^(N+n))^b) ∧
    ∑' n : ℕ, ((2:ℝ)^(N+n))^b ≤ T^b / (1-(2:ℝ)^b) := by
  let r : ℝ := (2:ℝ)^b
  have hr : r < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two hb
  have hr' : 0 ≤ r := by dsimp [r]; positivity
  simp only [dyadic_rpow_pow]
  simp only [pow_add]
  have hs := (hasSum_geometric_of_norm_lt_one (ξ := r)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hr'] using hr)).mul_left (r^N)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, ← div_eq_mul_inv]
  change ((2:ℝ)^b)^N / (1-(2:ℝ)^b) ≤ _
  rw [← dyadic_rpow_pow]
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos hT hNT hb.le) (by linarith)

end Selberg
