module

public import B0193.Statements.Main
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

open NumberField NumberField.InfinitePlace Module
open scoped Real

namespace B0193

private theorem factorial_bound (n : ℕ) (hn : 4 ≤ n) :
    (2 : ℝ) ^ n < (n : ℝ) ^ (n * 2) / ((4 / 3) ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h : (3 : ℝ) ≤ (1 + 1 / n : ℝ) ^ (2 * n) := by
      refine le_trans ?_ (one_add_mul_le_pow
        (by linarith [one_div_pos.mpr hn'] : (-2 : ℝ) ≤ 1 / n) (2 * n))
      push_cast
      field_simp
      linarith
    calc
      (2 : ℝ) ^ (n + 1) <
          ((n : ℝ) ^ (n * 2) / ((4 / 3) ^ n * (n.factorial : ℝ) ^ 2)) * (3 / (4 / 3)) := by
        rw [pow_succ]
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ih (by norm_num) (by positivity)
          (by positivity)
      _ ≤ ((n : ℝ) ^ (n * 2) / ((4 / 3) ^ n * (n.factorial : ℝ) ^ 2)) *
          ((1 + 1 / n : ℝ) ^ (2 * n) / (4 / 3)) := by gcongr
      _ = _ := by
        rw [Nat.factorial_succ, add_mul n 1 2, one_mul, pow_add, pow_succ (4 / 3 : ℝ)]
        push_cast
        rw [mul_comm 2 n, show (1 + 1 / n : ℝ) = (n + 1) / n by field_simp,
          div_pow ((n : ℝ) + 1) n (n * 2)]
        field_simp

theorem discriminant_bound : Statements.DiscriminantBound := by
  intro L _ _ hn
  have hc : 2 * nrComplexPlaces L ≤ finrank ℚ L := by
    rw [← card_add_two_mul_card_eq_rank]
    exact Nat.le_add_left _ _
  have hb : (4 / π : ℝ) ^ (2 * nrComplexPlaces L) ≤ (4 / 3 : ℝ) ^ finrank ℚ L := by
    calc
      _ ≤ (4 / 3 : ℝ) ^ (2 * nrComplexPlaces L) := by
        apply pow_le_pow_left₀ (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        exact Real.pi_gt_three.le
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc
  have h : (2 : ℝ) ^ finrank ℚ L < |(discr L : ℝ)| := by
    rw [← Int.cast_abs]
    refine lt_of_lt_of_le (factorial_bound _ hn) (le_trans ?_ (abs_discr_ge' L))
    rw [mul_comm 2 (finrank ℚ L)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
  exact_mod_cast h

end B0193
