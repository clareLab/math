module

public import B0198.Arithmetic.EulerComparison
public import B0198.Arithmetic.SmoothSum

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {χ : RayCharacter K}

theorem prime_dvd_of_zero {p : PrimeIdeal K} (hz : χ.value p.asIdeal = 0) :
    p.asIdeal ∣ χ.modulus.val := by
  apply Ideal.dvd_iff_le.mpr
  by_contra hn
  have hc : IsCoprime p.asIdeal χ.modulus.val := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hh
    exact hn (le_sup_right.trans_eq (p.isMaximal.eq_of_le hh le_sup_left).symm)
  have he : ‖χ.value p.asIdeal‖ = 1 := χ.norm_eq (integralPrime p) hc
  simp [hz] at he

theorem log_eulerRatio_le (hq : χ.Quadratic) (p : PrimeIdeal K) :
    Real.log (eulerRatio χ p) ≤
      2 * (if χ.value p.asIdeal = -1 then (primeNorm p)⁻¹ else 0) +
      (if p.asIdeal ∣ χ.modulus.val then (primeNorm p)⁻¹ else 0) +
      4 * (primeNorm p ^ 2)⁻¹ := by
  have hp := primeNorm_two_le p
  have hp' := primeNorm_pos p
  have hp1 : 0 < primeNorm p - 1 := by linarith
  have he : 1 / (primeNorm p - 1) ≤ (primeNorm p)⁻¹ + 2 * (primeNorm p ^ 2)⁻¹ := by
    field_simp
    linarith
  have hn : 0 ≤ (if p.asIdeal ∣ χ.modulus.val then (primeNorm p)⁻¹ else 0) := by
    split <;> positivity
  have hd : 0 ≤ (primeNorm p ^ 2)⁻¹ := by positivity
  refine (Real.log_le_sub_one_of_pos (eulerRatio_pos χ p)).trans ?_
  have h : χ.value p.asIdeal = 0 ∨ χ.value p.asIdeal = 1 ∨ χ.value p.asIdeal = -1 :=
    RayCharacter.value_cases hq (integralPrime p)
  rcases h with h | h | h
  · rw [ite_eq_left (prime_dvd_of_zero h)]
    norm_num [eulerRatio, h]
    linarith [show primeNorm p / (primeNorm p - 1) - 1 = 1 / (primeNorm p - 1) by field_simp; ring]
  · norm_num [eulerRatio, h]
    linarith
  · norm_num [eulerRatio, h]
    linarith [show (primeNorm p + 1) / (primeNorm p - 1) - 1 = 2 * (1 / (primeNorm p - 1))
      by field_simp; ring]

theorem log_eulerProduct_le (hq : χ.Quadratic) (Y : ℝ) :
    Real.log (∏ p ∈ primesUpTo K Y, eulerRatio χ p) ≤
      2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y +
      excludedReciprocals χ.modulus + 4 * ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹ := by
  let s := primesUpTo K Y
  have hh := (summable_reciprocal_square K).sum_le_tsum (s.image integralPrime)
    (fun _ _ => by positivity)
  rw [sum_image integralPrime_injective.injOn] at hh
  have hx : reciprocalSum (fun p : PrimeIdeal K => p.asIdeal ∣ χ.modulus.val) Y ≤
      excludedReciprocals χ.modulus := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le)
    intro p hp
    have hd := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨(mem_primesUpTo (idealNorm_pos χ.modulus).le p).mpr
      (norm_le_of_dvd (I := integralPrime p) (J := χ.modulus)
        (nonZeroDivisors_dvd_iff_dvd_coe.mpr hd)), hd⟩
  rw [Real.log_prod (fun p _ => (eulerRatio_pos χ p).ne')]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hx)
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)))
  simp only [reciprocalSum, sum_filter, mul_sum, ← sum_add_distrib, s]
  exact sum_le_sum fun p _ => log_eulerRatio_le hq p

end B0198.Arithmetic
