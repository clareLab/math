module

public import B0198.Arithmetic.IdealCountDegree

public section

namespace B0198.Arithmetic

open NumberField Module Finset

theorem log_power_le_radius (n : ℕ) {A R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    ((1 + Real.log (A * R ^ n)) ^ n) ^ 2 ≤
      ((1 + Real.log A + n) ^ n) ^ 2 * (Nat.factorial (n * 2) * Real.exp 1) * R := by
  have hp := one_pos.trans_le hr
  have hl := Real.log_nonneg hr
  have hh := Real.log_nonneg ha
  have he := Real.pow_div_factorial_le_exp (1 + Real.log R) (by linarith) (n * 2)
  rw [div_le_iff₀ (by positivity), Real.exp_add, Real.exp_log hp] at he
  rw [Real.log_mul (one_pos.trans_le ha).ne' (pow_ne_zero _ hp.ne'), Real.log_pow]
  calc
    _ ≤ (((1 + Real.log A + n) * (1 + Real.log R)) ^ n) ^ 2 := by
      gcongr
      nlinarith
    _ = ((1 + Real.log A + n) ^ n) ^ 2 * (1 + Real.log R) ^ (n * 2) := by
      rw [mul_pow, mul_pow, pow_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

theorem idealCount_radius (n : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type*) [Field K] [NumberField K], finrank ℚ K ≤ n →
      ∀ R : ℝ, 1 ≤ R → ((idealsUpTo K (A * R ^ n)).card : ℝ) ≤ C * R * R ^ n := by
  obtain ⟨B, hb, h⟩ := idealCount_diagonal n
  let D := ((1 + Real.log A + n) ^ n) ^ 2 * (Nat.factorial (n * 2) * Real.exp 1)
  have hd : 0 < D := by
    have := Real.log_nonneg ha
    unfold D
    positivity
  refine ⟨B * A * D, by positivity, fun K _ _ hn R hr => ?_⟩
  have hp := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (n := n) hr)
  have hsub : idealsUpTo K (A * R ^ n) ⊆ idealsUpTo K (3 * (A * R ^ n)) := by
    intro I hi
    rw [mem_idealsUpTo (by linarith)]
    exact ((mem_idealsUpTo (by linarith) _).mp hi).trans (by linarith)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((h K hn _ hp).trans ?_)
  exact (mul_le_mul_of_nonneg_left (log_power_le_radius n ha hr)
    (by positivity : 0 ≤ B * (A * R ^ n))).trans_eq (by unfold D; ring)

end B0198.Arithmetic
