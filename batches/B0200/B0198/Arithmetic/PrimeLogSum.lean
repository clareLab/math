module

public import B0198.Arithmetic.PrimeProduct

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem primeLog_nonneg (p : PrimeIdeal K) :
    0 ≤ Real.log (primeNorm p) :=
  Real.log_nonneg (one_le_idealNorm (integralPrime p))

theorem log_prime_divisors_le (s : Finset (PrimeIdeal K)) (I : IntegralIdeal K) :
    ∑ p ∈ s with integralPrime p ∣ I, Real.log (primeNorm p) ≤ Real.log (idealNorm I) := by
  let t := s.filter fun p => integralPrime p ∣ I
  have hd : supportIdeal t ∣ I := by
    rw [nonZeroDivisors_dvd_iff_dvd_coe]
    apply prod_dvd_of_coprime (s := fun p : PrimeIdeal K => p.asIdeal) (t := t)
    · exact fun _ _ _ _ h => primeIdeal_coprime h
    · exact fun _ h => nonZeroDivisors_dvd_iff_dvd_coe.mp (mem_filter.mp h).2
  have h := Real.log_le_log (idealNorm_pos _) (norm_le_of_dvd hd)
  rw [norm_supportIdeal, Real.log_prod (fun p _ => (primeNorm_pos p).ne')] at h
  exact h

theorem log_multiples_sum (K : Type*) [Field K] [NumberField K] (Y : ℝ) (hy : 1 ≤ Y) :
    ∑ p ∈ primesUpTo K Y, Real.log (primeNorm p) *
      (idealsUpTo K (Y / primeNorm p)).card ≤ (idealsUpTo K Y).card * Real.log Y := by
  have hp := one_pos.trans_le hy
  let t := idealsUpTo K Y
  have he (p : PrimeIdeal K) : Real.log (primeNorm p) *
      (idealsUpTo K (Y / primeNorm p)).card =
      ∑ I ∈ t, if integralPrime p ∣ I then Real.log (primeNorm p) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    unfold t
    rw [multiplesUpTo _ hp.le, card_image_of_injective _ (mul_right_injective _)]
    rfl
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => Real.log Y) ?_).trans_eq (by simp [t])
  intro I hi
  rw [← sum_filter]
  exact (log_prime_divisors_le _ _).trans
    (Real.log_le_log (idealNorm_pos _) ((mem_idealsUpTo hp.le I).mp hi))

theorem log_prime_sum_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ p ∈ primesUpTo K Y, Real.log (primeNorm p) / primeNorm p ≤ C * Real.log Y := by
  obtain ⟨a, ha, hl⟩ := squarefree_linear_lower K
  obtain ⟨b, hb, hu⟩ := idealCount_linear_bound K
  refine ⟨b / a, div_pos hb ha, fun Y hy => ?_⟩
  have hp := one_pos.trans_le hy
  apply le_of_mul_le_mul_left _ (mul_pos ha hp)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans ((log_multiples_sum K Y hy).trans ?_)
  · intro p h
    have hh := hl (Y / primeNorm p) ((one_le_div (primeNorm_pos p)).mpr
      ((mem_primesUpTo hp.le p).mp h))
    have ht := hh.trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    exact (show a * Y * (Real.log (primeNorm p) / primeNorm p) =
      Real.log (primeNorm p) * (a * (Y / primeNorm p)) by ring).trans_le
        (mul_le_mul_of_nonneg_left ht (primeLog_nonneg p))
  · exact (mul_le_mul_of_nonneg_right (hu Y hp.le) (Real.log_nonneg hy)).trans_eq
      (by field_simp)

end B0198.Arithmetic
