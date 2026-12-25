module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace B0122

open Filter

theorem tendsto_pow_mul_pow_zero (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ n * r ^ L) atTop (nhds 0) :=
  tendsto_pow_const_mul_const_pow_of_abs_lt_one n (by rw [abs_of_nonneg hr0]; exact hr1)

theorem exists_pow_mul_pow_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, (L : ℝ) ^ n * r ^ L ≤ C := by
  obtain ⟨C, hC⟩ := (tendsto_pow_mul_pow_zero n hr0 hr1).bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun L => (hC ⟨L, rfl⟩).trans (le_max_left _ _)⟩

theorem exists_pow_mul_pow_le_sqrt (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, (L : ℝ) ^ n * r ^ L ≤ C * Real.sqrt r ^ L := by
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hs1 : Real.sqrt r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hr0 hr1
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_pow_le n hs0 hs1
  refine ⟨C, hC0, fun L => ?_⟩
  have hr : r ^ L = Real.sqrt r ^ L * Real.sqrt r ^ L := by
    rw [← mul_pow, Real.mul_self_sqrt hr0]
  rw [hr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC L) (pow_nonneg hs0 L)

theorem eventually_pow_mul_pow_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ L₁ : ℕ, ∀ L ≥ L₁, (L : ℝ) ^ n * r ^ L ≤ ε := by
  have h := (tendsto_pow_mul_pow_zero n hr0 hr1).eventually (Iic_mem_nhds hε)
  rw [eventually_atTop] at h
  exact h

theorem two_rpow_neg_mul_eq_pow (c : ℝ) (L : ℕ) (m : ℕ) :
    (2 : ℝ) ^ (-(m * c * L)) = ((2 : ℝ) ^ (-c)) ^ (m * L) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  push_cast
  ring_nf

end B0122
