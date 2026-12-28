module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace B0175

open Real

theorem exp_neg_mul_binEntropy_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {n i : ℕ} (hin : i ≤ n)
    (hi : (i : ℝ) ≤ δ * n) : exp (-(n * binEntropy δ)) ≤ δ ^ i * (1 - δ) ^ (n - i) := by
  have h1 : 0 < 1 - δ := by linarith
  have hlog : log δ ≤ log (1 - δ) := log_le_log hδ0 (by linarith)
  have hprod : 0 ≤ ((i : ℝ) - δ * n) * (log δ - log (1 - δ)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hrw : δ ^ i * (1 - δ) ^ (n - i) = exp (i * log δ + ((n : ℝ) - i) * log (1 - δ)) := by
    rw [exp_add, ← Nat.cast_sub hin, exp_nat_mul, exp_nat_mul, exp_log hδ0, exp_log h1]
  rw [hrw, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  apply exp_le_exp.mpr
  have key : (i : ℝ) * log δ + ((n : ℝ) - i) * log (1 - δ) -
      (-(n * (-δ * log δ + -(1 - δ) * log (1 - δ)))) =
      ((i : ℝ) - δ * n) * (log δ - log (1 - δ)) := by ring
  linarith

theorem card_small_finsets_le {V : Type*} [Fintype V] [DecidableEq V] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) :
    (((Finset.univ : Finset (Finset V)).filter fun S => (S.card : ℝ) ≤ δ * Fintype.card V).card
      : ℝ) ≤ exp (Fintype.card V * binEntropy δ) := by
  set n := Fintype.card V
  set s := (Finset.univ : Finset (Finset V)).filter fun S => (S.card : ℝ) ≤ δ * n
  have h1 : 0 < 1 - δ := by linarith
  have hpos : 0 < exp (-(n * binEntropy δ)) := exp_pos _
  have hsum : ∑ S ∈ (Finset.univ : Finset V).powerset,
      δ ^ S.card * (1 - δ) ^ (n - S.card) = 1 := by
    have h := Finset.sum_pow_mul_eq_add_pow δ (1 - δ) (Finset.univ : Finset V)
    rw [Finset.card_univ, show δ + (1 - δ) = 1 by ring, one_pow] at h
    exact h
  have hle : (s.card : ℝ) * exp (-(n * binEntropy δ)) ≤ 1 := by
    calc (s.card : ℝ) * exp (-(n * binEntropy δ)) = ∑ _S ∈ s, exp (-(n * binEntropy δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ s, δ ^ S.card * (1 - δ) ^ (n - S.card) := by
          refine Finset.sum_le_sum fun S hS => ?_
          refine exp_neg_mul_binEntropy_le hδ0 hδ (Finset.card_le_univ S) ?_
          exact (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ (Finset.univ : Finset V).powerset, δ ^ S.card * (1 - δ) ^ (n - S.card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => by positivity
          intro S _
          exact Finset.mem_powerset.mpr (Finset.subset_univ S)
      _ = 1 := hsum
  calc (s.card : ℝ) ≤ 1 / exp (-(n * binEntropy δ)) := (le_div_iff₀ hpos).mpr hle
    _ = exp (n * binEntropy δ) := by rw [exp_neg, one_div, inv_inv]

end B0175
