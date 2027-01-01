module

public import B0198.Arithmetic.PrimeProjection

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

theorem nonsplit_prime_sum_bound (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    ∃ B : ℝ, 0 < B ∧ ∀ Y : ℝ, 0 ≤ Y →
      ∑ p ∈ primesUpTo K Y with ¬ splitsCompletely L p, primeFiberSum L p Y ≤ B := by
  let d : ℝ := Module.finrank K L
  let A := ∑' I : IntegralIdeal K, (idealNorm I ^ 2)⁻¹
  have ha : 0 ≤ A := tsum_nonneg fun _ => by positivity
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨d * (A + (ramifiedPrimes K L).card) + 1, by positivity, fun Y _ => ?_⟩
  let s := (primesUpTo K Y).filter fun p => ¬ splitsCompletely L p
  have hh : ∑ p ∈ s, (primeNorm p ^ 2)⁻¹ ≤ A := by
    have h := (summable_reciprocal_square K).sum_le_tsum (s.image integralPrime)
      (fun _ _ => by positivity)
    rw [sum_image integralPrime_injective.injOn] at h
    exact h
  have hr : ∑ p ∈ s, (if p ∈ ramifiedPrimes K L then (1 : ℝ) else 0) ≤
      (ramifiedPrimes K L).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  refine (sum_le_sum fun p h => primeFiberSum_bound (Y := Y) L
    (p := p) (mem_filter.mp h).2).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hh hr) hd.le).trans
    (le_add_of_nonneg_right zero_le_one)

theorem split_prime_sum_eq (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {Y : ℝ} (hy : 0 ≤ Y) :
    reciprocalSum (fun _ : PrimeIdeal L => True) Y =
      Module.finrank K L * reciprocalSum (K := K) (splitsCompletely L) Y +
        ∑ p ∈ primesUpTo K Y with ¬ splitsCompletely L p, primeFiberSum L p Y := by
  rw [← primeFiberSum_total K L hy, ← sum_filter_add_sum_filter_not
    (primesUpTo K Y) (splitsCompletely L), reciprocalSum, mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun p h =>
    primeFiberSum_split L hy (mem_filter.mp h).1 (mem_filter.mp h).2)

theorem splitReciprocals : Statements.SplitReciprocals := by
  intro K L _ _ _ _ _ _ _
  obtain ⟨C, hc, he⟩ := mertens L
  obtain ⟨B, hb, hu⟩ := nonsplit_prime_sum_bound K L
  have hd : 0 < (Module.finrank K L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨(C + B) / Module.finrank K L, by positivity, fun Y hy => ?_⟩
  have hp : 0 ≤ Y := by linarith
  have h := he Y hy
  rw [split_prime_sum_eq K L hp, abs_le] at h
  have hn : 0 ≤ ∑ p ∈ primesUpTo K Y with ¬ splitsCompletely L p, primeFiberSum L p Y :=
    sum_nonneg fun p _ => sum_nonneg fun q _ => (inv_pos.mpr (primeNorm_pos q)).le
  rw [sub_div' hd.ne', abs_div, abs_of_pos hd, div_le_div_iff_of_pos_right hd, abs_le]
  constructor <;> linarith [hu Y hp]

end B0198.Arithmetic
