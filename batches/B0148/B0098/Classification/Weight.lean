module

public import B0098.Classification.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace B0098

open Statements

theorem log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem prod_weight_eq_exp {n : ℕ} (J : Fin n → Fin 4) :
    (∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)) =
      Real.exp (-(n * Real.log 6) + (∑ i, (if J i = 0 then (1 : ℝ) else 0)) * Real.log 3) := by
  have e : -(n * Real.log 6) + (∑ i, (if J i = 0 then (1 : ℝ) else 0)) * Real.log 3 =
      ∑ i, (if J i = 0 then -Real.log 2 else -Real.log 6) := by
    rw [Finset.sum_mul, show -(n * Real.log 6) = ∑ _i : Fin n, -Real.log 6 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [log_six_eq]
      ring
    · ring
  rw [e, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  · rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

theorem sum_prod_weight_exp {n : ℕ} (s : ℝ) :
    ∑ J : Fin n → Fin 4, (∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)) *
        Real.exp (s * ∑ i, (if J i = 0 then (1 : ℝ) else 0)) =
      ((Real.exp s + 1) / 2) ^ n := by
  have e : ∀ J : Fin n → Fin 4, (∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)) *
      Real.exp (s * ∑ i, (if J i = 0 then (1 : ℝ) else 0)) =
      ∏ i, ((if J i = 0 then (1 / 2 : ℝ) else 1 / 6) *
        Real.exp (s * (if J i = 0 then (1 : ℝ) else 0))) := by
    intro J
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp only [e]
  rw [← Fintype.prod_sum (fun _ j => (if j = 0 then (1 / 2 : ℝ) else 1 / 6) *
    Real.exp (s * (if j = 0 then (1 : ℝ) else 0))), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fin.sum_univ_four]
  congr 1
  simp only [Fin.isValue, ite_true, mul_one, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_false, mul_zero,
    Real.exp_zero]
  ring

theorem exp_add_one_div_two_le (s : ℝ) :
    (Real.exp s + 1) / 2 ≤ Real.exp (s / 2 + (s / 2) ^ 2 / 2) := by
  have e : (Real.exp s + 1) / 2 = Real.exp (s / 2) * Real.cosh (s / 2) := by
    rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    · ring_nf
    · rw [add_neg_cancel, Real.exp_zero]
  rw [e, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le

theorem typical_weight : TypicalWeight := by
  intro n θ hθ
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs : 0 ≤ 4 * θ / Real.log 3 := div_nonneg (by linarith) hL.le
  have hterm : ∀ J : Fin n → Fin 4,
      (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - θ))) <
          ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
        then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) ≤
      Real.exp (-(4 * θ / Real.log 3) * (n / 2 + n * θ / Real.log 3)) *
        ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)) *
          Real.exp (4 * θ / Real.log 3 * ∑ i, (if J i = 0 then (1 : ℝ) else 0))) := by
    intro J
    have hμ0 : 0 ≤ ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
    split_ifs with h
    · rw [prod_weight_eq_exp J] at h
      have h1 := Real.exp_lt_exp.mp h
      rw [log_six_eq] at h1
      have h2 : n / 2 * Real.log 3 + n * θ ≤
          (∑ i, (if J i = 0 then (1 : ℝ) else 0)) * Real.log 3 := by linarith
      have h3 : 0 ≤ 4 * θ / Real.log 3 * ((∑ i, (if J i = 0 then (1 : ℝ) else 0)) -
          (n / 2 + n * θ / Real.log 3)) := by
        refine mul_nonneg hs ?_
        rw [show (∑ i, (if J i = 0 then (1 : ℝ) else 0)) - (n / 2 + n * θ / Real.log 3) =
          ((∑ i, (if J i = 0 then (1 : ℝ) else 0)) * Real.log 3 -
            (n / 2 * Real.log 3 + n * θ)) / Real.log 3 by field_simp]
        exact div_nonneg (by linarith) hL.le
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (prod_weight_eq_exp J ▸ hμ0) (Real.one_le_exp ?_)
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hμ0 (Real.exp_pos _).le)
  refine (Finset.sum_le_sum fun J _ => hterm J).trans ?_
  rw [← Finset.mul_sum, sum_prod_weight_exp]
  have h1 := pow_le_pow_left₀ (by positivity) (exp_add_one_div_two_le (4 * θ / Real.log 3)) n
  rw [← Real.exp_nat_mul] at h1
  calc Real.exp (-(4 * θ / Real.log 3) * (n / 2 + n * θ / Real.log 3)) *
        ((Real.exp (4 * θ / Real.log 3) + 1) / 2) ^ n
      ≤ Real.exp (-(4 * θ / Real.log 3) * (n / 2 + n * θ / Real.log 3)) *
          Real.exp (n * (4 * θ / Real.log 3 / 2 + (4 * θ / Real.log 3 / 2) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-(2 * n * θ ^ 2 / Real.log 3 ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

end B0098
