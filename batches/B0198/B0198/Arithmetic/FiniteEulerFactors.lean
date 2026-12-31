module

public import B0198.Arithmetic.RayHarmonic
public import B0198.Arithmetic.PrimeProduct

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primePart (χ : RayCharacter K) (s : Finset (PrimeIdeal K))
    (I : IntegralIdeal K) : ℂ :=
  ∏ p ∈ s, χ.value p.asIdeal ^ multiplicity p.asIdeal I.val

theorem primePart_eq (χ : RayCharacter K) {Y : ℝ} {I : IntegralIdeal K}
    (hi : idealNorm I ≤ Y) : primePart χ (primesUpTo K Y) I = χ.value I.val := by
  let f (p : PrimeIdeal K) := p.asIdeal ^ multiplicity p.asIdeal I.val
  have he : ∏ p ∈ primesUpTo K Y, f p = I.val := by
    refine Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_pow_multiplicity
      (nonZeroDivisors.coe_ne_zero I))
    symm
    apply finprod_eq_prod_of_mulSupport_subset f
    intro p hp
    have hd : p.asIdeal ∣ I.val := by
      by_contra hn
      exact hp (by simp [f, multiplicity_eq_zero_of_not_dvd hn])
    have hl := norm_le_of_dvd (I := integralPrime p) (J := I)
      (nonZeroDivisors_dvd_iff_dvd_coe.mpr hd)
    exact (mem_primesUpTo ((idealNorm_pos I).le.trans hi) _).mpr (hl.trans hi)
  simpa only [map_prod, f, map_pow, primePart] using congrArg χ.value he

theorem primePart_mul (χ : RayCharacter K) (s : Finset (PrimeIdeal K)) (p : PrimeIdeal K)
    (I : IntegralIdeal K) :
    primePart χ s (integralPrime p * I) =
      (if p ∈ s then χ.value p.asIdeal else 1) * primePart χ s I := by
  have hn := nonZeroDivisors.coe_ne_zero (integralPrime p * I)
  change p.asIdeal * I.val ≠ 0 at hn
  have he (q : PrimeIdeal K) :
      χ.value q.asIdeal ^ multiplicity q.asIdeal (p.asIdeal * I.val) =
        (if q = p then χ.value q.asIdeal else 1) *
          χ.value q.asIdeal ^ multiplicity q.asIdeal I.val := by
    rw [multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime hn),
      prime_multiplicity, pow_add]
    split <;> simp
  unfold primePart
  change (∏ q ∈ s, χ.value q.asIdeal ^ multiplicity q.asIdeal (p.asIdeal * I.val)) = _
  simp_rw [he]
  rw [prod_mul_distrib, prod_ite_eq']

theorem harmonicSum_change_prime (χ : RayCharacter K) {s : Finset (PrimeIdeal K)}
    {p : PrimeIdeal K} (hp : p ∉ s) {X : ℝ} (hx : 0 ≤ X) :
    harmonicSum (primePart χ s) X - harmonicSum (primePart χ (insert p s)) X =
      (harmonicSum (primePart χ s) (X / primeNorm p) -
        χ.value p.asIdeal * harmonicSum (primePart χ (insert p s)) (X / primeNorm p)) /
          (primeNorm p : ℂ) := by
  let F := primePart χ s
  let G := primePart χ (insert p s)
  let f (I : IntegralIdeal K) := F I / (idealNorm I : ℂ) - G I / (idealNorm I : ℂ)
  have he : ∑ I ∈ (idealsUpTo K X).filter (integralPrime p ∣ ·), f I =
      ∑ I ∈ idealsUpTo K X, f I := by
    refine sum_subset (filter_subset _ _) fun I hi hh => ?_
    have hn : ¬ p.asIdeal ∣ I.val := fun h =>
      hh (mem_filter.mpr ⟨hi, nonZeroDivisors_dvd_iff_dvd_coe.mpr h⟩)
    simp [f, F, G, primePart, prod_insert hp, multiplicity_eq_zero_of_not_dvd hn]
  rw [multiplesUpTo _ hx, sum_image (mul_right_injective (integralPrime p)).injOn] at he
  unfold harmonicSum
  rw [← sum_sub_distrib, ← he, mul_sum, ← sum_sub_distrib, sum_div]
  change ∑ I ∈ idealsUpTo K (X / primeNorm p), f (integralPrime p * I) = _
  refine sum_congr rfl fun I _ => ?_
  simp only [f, F, G, idealNorm_mul, Complex.ofReal_mul, primePart_mul, ite_eq_right hp,
    mem_insert_self, ite_true, one_mul]
  change _ / ((primeNorm p : ℂ) * _) - _ / ((primeNorm p : ℂ) * _) = _
  ring

end B0198.Arithmetic
