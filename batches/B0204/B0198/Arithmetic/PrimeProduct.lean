module

public import B0198.Arithmetic.SquarefreeHarmonic

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem supportIdeal_injective : Function.Injective (supportIdeal (K := K)) := by
  intro s t h
  ext p
  have he := multiplicity_supportIdeal p s
  rw [h, multiplicity_supportIdeal] at he
  split_ifs at he <;> simp_all

theorem norm_le_of_dvd {I J : IntegralIdeal K} (h : I ∣ J) : idealNorm I ≤ idealNorm J := by
  obtain ⟨L, rfl⟩ := h
  rw [idealNorm_mul]
  exact le_mul_of_one_le_right (idealNorm_pos I).le (one_le_idealNorm L)

theorem squarefree_exists_support {I : IntegralIdeal K} (hi : Squarefree I.val)
    {Y : ℝ} (hy : idealNorm I ≤ Y) :
    ∃ s ∈ (primesUpTo K Y).powerset, supportIdeal s = I := by
  let s := (primesUpTo K Y).filter fun p => p.asIdeal ∣ I.val
  have hp (p : PrimeIdeal K) : p ∈ s ↔ p.asIdeal ∣ I.val := by
    refine (mem_filter.trans (and_iff_right_of_imp ?_))
    intro hd
    have hl := norm_le_of_dvd (I := integralPrime p) (J := I)
      (nonZeroDivisors_dvd_iff_dvd_coe.mpr hd)
    exact (mem_primesUpTo ((idealNorm_pos I).le.trans hy) p).mpr (hl.trans hy)
  refine ⟨s, mem_powerset.mpr (filter_subset _ _), Subtype.ext ?_⟩
  have hn := nonZeroDivisors.coe_ne_zero I
  have hf : isOutsideSquarefree ∅ I := ⟨hi, by
    rw [rayModulus, prod_empty]
    exact isCoprime_one_right⟩
  have he (p : PrimeIdeal K) :
      multiplicity p.asIdeal (supportIdeal s).val = multiplicity p.asIdeal I.val := by
    simp only [multiplicity_supportIdeal, hp]
    split_ifs with h
    · exact le_antisymm
        ((FiniteMultiplicity.of_prime_left p.prime hn).pow_dvd_iff_le_multiplicity.mp
          (by simpa using h)) (hf.multiplicity_le p)
    · exact (multiplicity_eq_zero_of_not_dvd h).symm
  exact (Ideal.finprod_heightOneSpectrum_pow_multiplicity
    (nonZeroDivisors.coe_ne_zero _)).symm.trans ((finprod_congr fun p => by rw [he p]).trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity hn))

noncomputable def primeProduct (s : Finset (PrimeIdeal K)) : ℝ :=
  ∏ p ∈ s, (1 + (primeNorm p)⁻¹)

theorem primeProduct_eq (s : Finset (PrimeIdeal K)) :
    primeProduct s = ∑ t ∈ s.powerset, (idealNorm (supportIdeal t))⁻¹ := by
  simp_rw [primeProduct, prod_one_add, norm_supportIdeal, prod_inv_distrib]

theorem primeProduct_lower (K : Type*) [Field K] [NumberField K] :
    ∃ a : ℝ, 0 < a ∧ ∀ Y : ℝ, 1 ≤ Y →
      a * Real.log Y ≤ primeProduct (primesUpTo K Y) := by
  obtain ⟨a, ha, hl⟩ := squarefree_harmonic_lower K
  refine ⟨a, ha, fun Y hy => (hl Y hy).trans ?_⟩
  let s := (primesUpTo K Y).powerset.image supportIdeal
  have hs : idealSublevel (fun I : IntegralIdeal K => Squarefree I.val) ⌊Y⌋₊ ⊆ s := by
    intro I hi
    obtain ⟨hn, hf⟩ := (mem_idealSublevel _ _ _).mp hi
    exact mem_image.mpr (squarefree_exists_support hf (Nat.le_floor_iff
      (zero_le_one.trans hy) |>.mp hn))
  have he := sum_le_sum_of_subset_of_nonneg (f := fun I => (idealNorm I)⁻¹)
    hs (fun I _ _ => (inv_pos.mpr (idealNorm_pos I)).le)
  unfold s at he
  rw [sum_image supportIdeal_injective.injOn] at he
  rw [primeProduct_eq]
  exact he

end B0198.Arithmetic
