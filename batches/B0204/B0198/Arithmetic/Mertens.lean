module

public import B0198.Arithmetic.PrimeProductBound

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem log_primeProduct_bounds (s : Finset (PrimeIdeal K)) :
    Real.log (primeProduct s) ≤ ∑ p ∈ s, (primeNorm p)⁻¹ ∧
    ∑ p ∈ s, (primeNorm p)⁻¹ ≤ Real.log (primeProduct s) +
      ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹ := by
  have hp (p : PrimeIdeal K) : 0 < 1 + (primeNorm p)⁻¹ :=
    add_pos one_pos (inv_pos.mpr (primeNorm_pos p))
  rw [primeProduct, Real.log_prod (fun p _ => (hp p).ne')]
  constructor
  · exact sum_le_sum fun p _ => by simpa using Real.log_le_sub_one_of_pos (hp p)
  · have hh := (summable_reciprocal_square K).sum_le_tsum (s.image integralPrime)
      (fun _ _ => by positivity)
    rw [sum_image integralPrime_injective.injOn] at hh
    refine le_trans ?_ (add_le_add_right hh _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    change (primeNorm p)⁻¹ ≤ Real.log _ + (primeNorm p ^ 2)⁻¹
    rw [← sub_le_iff_le_add, ← inv_pow]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (hp p))
    have h := (inv_pos.mpr (primeNorm_pos p))
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (hp p)]
    nlinarith [pow_pos h 3]

theorem mertens (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 3 ≤ Y →
      |reciprocalSum (fun _ : PrimeIdeal K => True) Y - Real.log (Real.log Y)| ≤ C := by
  obtain ⟨a, ha, hl⟩ := primeProduct_lower K
  obtain ⟨b, hb, hu⟩ := primeProduct_upper K
  let d := ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹
  refine ⟨|Real.log a| + |Real.log b| + |d| + 1, by positivity, fun Y hy => ?_⟩
  have hy' : 1 < Y := lt_of_lt_of_le (by norm_num) hy
  have hp := Real.log_pos hy'
  obtain ⟨he, hf⟩ := log_primeProduct_bounds (primesUpTo K Y)
  have hlo := (Real.log_le_log (mul_pos ha hp) (hl Y hy'.le)).trans he
  have hup := hf.trans (add_le_add_left (Real.log_le_log (primeProduct_pos _) (hu Y hy)) d)
  rw [Real.log_mul ha.ne' hp.ne'] at hlo
  rw [Real.log_mul hb.ne' hp.ne'] at hup
  simp only [reciprocalSum, filter_true]
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b), le_abs_self d,
    abs_nonneg (Real.log a), abs_nonneg (Real.log b), abs_nonneg d]

end B0198.Arithmetic
