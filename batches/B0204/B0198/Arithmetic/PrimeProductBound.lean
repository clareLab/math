module

public import B0198.Arithmetic.PrimeProductMoment

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem primeProduct_truncate (s : Finset (PrimeIdeal K)) (X : ℝ) (hx : 1 ≤ X) :
    primeProduct s * Real.log X ≤
      idealHarmonic (fun _ : IntegralIdeal K => True) ⌊X⌋₊ * Real.log X + primeLogMoment s := by
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_right (small_product_sum_le s X hx) (Real.log_nonneg hx)) _)
  rw [primeProduct_eq, sum_mul, sum_filter, sum_mul, primeLogMoment, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have hn := idealNorm_pos (supportIdeal t)
  have hl := Real.log_nonneg (one_le_idealNorm (supportIdeal t))
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  · rw [zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (one_pos.trans_le hx) (not_le.mp h).le)
      (inv_pos.mpr hn).le

theorem primeProduct_upper (K : Type*) [Field K] [NumberField K] :
    ∃ b : ℝ, 0 < b ∧ ∀ Y : ℝ, 3 ≤ Y →
      primeProduct (primesUpTo K Y) ≤ b * Real.log Y := by
  obtain ⟨C, hc, h⟩ := log_prime_sum_bound K
  obtain ⟨b, hb, hu⟩ := harmonic_upper K
  have ht : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨2 * b * ((Real.log 3)⁻¹ + 2 * C), by positivity, fun Y hy => ?_⟩
  have hy' : 1 < Y := lt_of_lt_of_le (by norm_num) hy
  have hp := Real.log_pos hy'
  let X := Real.exp (2 * C * Real.log Y)
  have hx : 1 ≤ X := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.log X = 2 * C * Real.log Y := Real.log_exp _
  let s := primesUpTo K Y
  have ha := primeProduct_truncate s X hx
  have hl := (primeLogMoment_le s).trans
    (mul_le_mul_of_nonneg_left (h Y hy'.le) (primeProduct_pos s).le)
  have hd := ha.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hu X hx) (Real.log_nonneg hx)) hl)
  rw [he] at hd
  have hi : 1 ≤ (Real.log 3)⁻¹ * Real.log Y := by
    rw [le_inv_mul_iff₀ ht, mul_one]
    exact Real.log_le_log (by norm_num) hy
  apply le_of_mul_le_mul_right _ (mul_pos hc hp)
  linarith only [hd, mul_le_mul_of_nonneg_right hi
    (show 0 ≤ 2 * b * C * Real.log Y by positivity)]

end B0198.Arithmetic
