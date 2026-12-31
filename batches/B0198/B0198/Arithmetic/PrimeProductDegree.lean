module

public import B0198.Arithmetic.PrimeFibers
public import B0198.Arithmetic.RationalIdeal

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem primesAbove_rational_card (K : Type*) [Field K] [NumberField K]
    (p : PrimeIdeal ℚ) : (primesAbove K p).card ≤ Module.finrank ℚ K := by
  let n := Ideal.absNorm p.asIdeal
  have hn : n ≠ 0 := (Ideal.absNorm_pos_of_nonZeroDivisors (integralPrime p)).ne'
  let I : IntegralIdeal K := ⟨Ideal.span {(n : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn))⟩
  have he : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal = I.val := by
    have hh : p.asIdeal = Ideal.span {(n : 𝓞 ℚ)} := rationalIdeal_absNorm (integralPrime p)
    rw [hh, Ideal.map_span, Set.image_singleton, map_natCast]
  have hd (q : PrimeIdeal K) (hq : q ∈ primesAbove K p) : integralPrime q ∣ I := by
    rw [nonZeroDivisors_dvd_iff_dvd_coe, ← he]
    exact (Ideal.liesOver_iff_dvd_map q.isPrime.ne_top).mp
      ((primeBelow_eq_iff _ _).mp ((mem_primesAbove _ _).mp hq)).2
  have hl := log_prime_divisors_le (primesAbove K p) I
  have hnorm : idealNorm I = primeNorm p ^ Module.finrank ℚ K := by
    simp only [idealNorm, I, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]
    rfl
  rw [filter_true_of_mem hd, hnorm, Real.log_pow] at hl
  have hle (q : PrimeIdeal K) (hq : q ∈ primesAbove K p) :
      Real.log (primeNorm p) ≤ Real.log (primeNorm q) := by
    have h := primeNorm_below (K := ℚ) q
    rw [(mem_primesAbove _ _).mp hq] at h
    exact Real.log_le_log (primeNorm_pos _) h
  have hu := (sum_le_sum hle).trans hl
  rw [sum_const, nsmul_eq_mul] at hu
  exact Nat.cast_le.mp ((mul_le_mul_iff_of_pos_right (Real.log_pos
    (lt_of_lt_of_le (by norm_num) (primeNorm_two_le p)))).mp hu)

theorem primeProduct_degree {Y : ℝ} (hy : 0 ≤ Y) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) :
    primeProduct (primesUpTo K Y) ≤ primeProduct (primesUpTo ℚ Y) ^ d := by
  have he : ∏ p ∈ primesUpTo ℚ Y,
      primeProduct ((primesUpTo K Y).filter fun q => primeBelow ℚ q = p) =
      primeProduct (primesUpTo K Y) :=
    prod_fiberwise_of_maps_to (fun q h =>
      (mem_primesUpTo hy (primeBelow ℚ q)).mpr ((primeNorm_below q).trans
        ((mem_primesUpTo hy q).mp h))) _
  rw [← he, primeProduct, ← prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => (primeProduct_pos _).le)
  intro p _
  let S := (primesUpTo K Y).filter fun q => primeBelow ℚ q = p
  have hs : S ⊆ primesAbove K p := fun q h => (mem_primesAbove _ _).mpr (mem_filter.mp h).2
  have hu : S.card ≤ d := (card_le_card hs).trans ((primesAbove_rational_card K p).trans hd)
  have hle (q : PrimeIdeal K) (hq : q ∈ S) : 1 + (primeNorm q)⁻¹ ≤ 1 + (primeNorm p)⁻¹ := by
    have h := primeNorm_below (K := ℚ) q
    rw [(mem_filter.mp hq).2] at h
    exact add_le_add le_rfl (inv_anti₀ (primeNorm_pos p) h)
  have hh := Finset.prod_le_prod₀ (fun q _ => add_nonneg zero_le_one
    (inv_pos.mpr (primeNorm_pos q)).le) hle
  rw [prod_const] at hh
  exact hh.trans (pow_le_pow_right₀ (le_add_of_nonneg_right
    (inv_pos.mpr (primeNorm_pos p)).le) hu)

end B0198.Arithmetic
