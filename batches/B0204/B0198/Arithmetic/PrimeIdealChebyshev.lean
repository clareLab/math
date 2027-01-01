module

public import B0198.Arithmetic.PrimeLogSum
public import Mathlib.NumberTheory.Chebyshev

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical nonZeroDivisors

theorem primeIdeal_chebyshev (K : Type*) [Field K] [NumberField K] (X : ℝ) (hx : 0 ≤ X) :
    ∑ p ∈ primesUpTo K X, Real.log (primeNorm p) ≤
      Module.finrank ℚ K * Real.log 4 * X := by
  let s := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let N := ∏ p ∈ s, p
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (mem_filter.mp hp).2.ne_zero
  let I : IntegralIdeal K := ⟨Ideal.span {(N : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn))⟩
  have hd (p : PrimeIdeal K) (hp : p ∈ primesUpTo K X) : integralPrime p ∣ I := by
    let := p.isMaximal
    obtain ⟨q, n, h, hq, hq', he⟩ := Ideal.exists_prime_and_absNorm_eq_pow p.asIdeal
    have hu : q ≤ ⌊X⌋₊ := by
      have hl := (mem_primesUpTo hx _).mp hp
      rw [primeNorm, he] at hl
      exact (Nat.le_self_pow h.ne' q).trans ((Nat.le_floor_iff hx).mpr hl)
    have hqN : q ∣ N := dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq'.pos, hu⟩, hq'⟩)
    rw [nonZeroDivisors_dvd_iff_dvd_coe]
    apply Ideal.dvd_span_singleton.mpr
    obtain ⟨a, ha⟩ := hqN
    rw [ha, Nat.cast_mul]
    exact p.asIdeal.mul_mem_right _ hq
  have ht := log_prime_divisors_le (primesUpTo K X) I
  rw [filter_true_of_mem hd] at ht
  have he : idealNorm I = (N : ℝ) ^ Module.finrank ℚ K := by
    simp only [idealNorm, I, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]
  rw [he, Real.log_pow, show (N : ℝ) = ∏ p ∈ s, (p : ℝ) by simp [N],
    Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero)] at ht
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx)
    (Nat.cast_nonneg _))

end B0198.Arithmetic
