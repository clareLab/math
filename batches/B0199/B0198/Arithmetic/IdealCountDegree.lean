module

public import B0198.Arithmetic.IdealProductBound

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem coprimeHarmonic_eq_one (K : Type*) [Field K] [NumberField K] {Y : ℝ} (hy : 1 ≤ Y) :
    coprimeHarmonic (primesUpTo K Y) Y = 1 := by
  have hp := zero_le_one.trans hy
  have he : ((idealsUpTo K Y).filter fun I => ∀ p ∈ primesUpTo K Y,
      ¬ integralPrime p ∣ I) = {1} := by
    ext I
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi, h⟩
      have hh (p : PrimeIdeal K) : ¬ p.asIdeal ∣ I.val := by
        intro hd
        have hd' : integralPrime p ∣ I := nonZeroDivisors_dvd_iff_dvd_coe.mpr hd
        exact h p ((mem_primesUpTo hp p).mpr ((norm_le_of_dvd hd').trans
          ((mem_idealsUpTo hp I).mp hi))) hd'
      apply Subtype.ext
      have hu := Ideal.finprod_heightOneSpectrum_pow_multiplicity (nonZeroDivisors.coe_ne_zero I)
      simp only [multiplicity_eq_zero_of_not_dvd (hh _), pow_zero, finprod_one] at hu
      exact hu.symm
    rintro rfl
    refine ⟨(mem_idealsUpTo hp _).mpr (by simpa [idealNorm] using hy), fun p _ h => ?_⟩
    exact p.prime.not_isUnit (isUnit_of_dvd_one
      (nonZeroDivisors_dvd_iff_dvd_coe.mp h))
  unfold coprimeHarmonic
  rw [he, sum_singleton]
  simp [idealNorm]

theorem idealCount_degree_bound (d : ℕ) {Y : ℝ} (hy : 1 ≤ Y) (hd : Module.finrank ℚ K ≤ d) :
    ((idealsUpTo K Y).card : ℝ) ≤ Y * (primeProduct (primesUpTo ℚ Y) ^ d) ^ 2 := by
  have hp := one_pos.trans_le hy
  have hh := coprimeHarmonic_bound (primesUpTo K Y) ∅ hp.le
  rw [union_empty, coprimeHarmonic_eq_one K hy, mul_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans
    (pow_le_pow_left₀ (primeProduct_pos _).le (primeProduct_degree hp.le hd) 2)) hp.le)
  simp only [coprimeHarmonic, notMem_empty, false_implies, implies_true, filter_true, mul_sum]
  rw [← mul_one ((idealsUpTo K Y).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro I hi
  rw [← div_eq_mul_inv, one_le_div (idealNorm_pos I)]
  exact (mem_idealsUpTo hp.le I).mp hi

theorem idealCount_diagonal (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
      ∀ B : ℝ, 1 ≤ B → ((idealsUpTo K (3 * B)).card : ℝ) ≤
        C * B * ((1 + Real.log B) ^ n) ^ 2 := by
  obtain ⟨a, ha, he⟩ := primeProduct_upper ℚ
  refine ⟨3 * ((2 * a) ^ n) ^ 2, by positivity, fun K _ _ hn B hb => ?_⟩
  have hp := one_pos.trans_le hb
  have h : primeProduct (primesUpTo ℚ (3 * B)) ≤ 2 * a * (1 + Real.log B) := by
    refine (he _ (by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith only [mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)) ha.le,
      mul_nonneg ha.le (Real.log_nonneg hb)]
  refine (idealCount_degree_bound n (by linarith : 1 ≤ 3 * B) hn).trans ?_
  have hu := pow_le_pow_left₀ (primeProduct_pos _).le h n
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos (primeProduct_pos _) _).le hu 2)
    (by positivity : 0 ≤ 3 * B)).trans_eq ?_
  rw [mul_pow (2 * a), mul_pow _ _ 2]
  ring

end B0198.Arithmetic
