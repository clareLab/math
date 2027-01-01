module

public import B0198.Arithmetic.Mertens
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset IsDedekindDomain
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L]

def primeBelow (K : Type*) [Field K] [NumberField K] [Algebra K L] (q : PrimeIdeal L) :
    PrimeIdeal K := HeightOneSpectrum.under (𝓞 K) q

theorem primeBelow_eq_iff (p : PrimeIdeal K) (q : PrimeIdeal L) :
    primeBelow K q = p ↔ q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := by
  rw [HeightOneSpectrum.ext_iff]
  exact ⟨fun h => ⟨q.isPrime, ⟨h.symm⟩⟩, fun h => h.2.1.symm⟩

noncomputable def primesAbove (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (p : PrimeIdeal K) : Finset (PrimeIdeal L) :=
  (Ideal.finite_factors (show Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal ≠ 0 from
    (Ideal.map_ne_bot_of_ne_bot p.ne_bot))).toFinset

theorem mem_primesAbove (p : PrimeIdeal K) (q : PrimeIdeal L) :
    q ∈ primesAbove L p ↔ primeBelow K q = p := by
  rw [primesAbove, Set.Finite.mem_toFinset, primeBelow_eq_iff]
  exact ⟨fun h => ⟨q.isPrime, (Ideal.liesOver_iff_dvd_map q.isPrime.ne_top).mpr h⟩,
    fun h => (Ideal.liesOver_iff_dvd_map q.isPrime.ne_top).mp h.2⟩

theorem primesAbove_card (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (p : PrimeIdeal K) :
    (primesAbove L p).card = (p.asIdeal.primesOver (𝓞 L)).ncard := by
  rw [← Set.ncard_coe_finset, primesAbove, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (HeightOneSpectrum.equivPrimesOver (𝓞 L) p.prime.ne_zero)

theorem primeNorm_pow {p : PrimeIdeal K} {q : PrimeIdeal L} (h : q ∈ primesAbove L p) :
    primeNorm p ^ q.asIdeal.inertiaDeg (𝓞 K) = primeNorm q := by
  have := ((primeBelow_eq_iff p q).mp ((mem_primesAbove p q).mp h)).2
  rw [primeNorm, primeNorm, ← Nat.cast_pow, Ideal.absNorm_pow_inertiaDeg]

theorem primeNorm_below (q : PrimeIdeal L) :
    primeNorm (primeBelow K q) ≤ primeNorm q := by
  rw [← primeNorm_pow ((mem_primesAbove (primeBelow K q) q).mpr rfl)]
  exact le_self_pow₀ (one_le_idealNorm (integralPrime (primeBelow K q)))
    (Ideal.inertiaDeg_pos q.asIdeal (𝓞 K)).ne'

theorem primeFiber_degree [FiniteDimensional K L] [IsGalois K L]
    {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q ∈ primesAbove L p) :
    (primesAbove L p).card * (q.asIdeal.ramificationIdx (𝓞 K) * q.asIdeal.inertiaDeg (𝓞 K)) =
      Module.finrank K L := by
  have := ((primeBelow_eq_iff p q).mp ((mem_primesAbove p q).mp h)).2
  let _ : MulSemiringAction Gal(L/K) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 K) K L (𝓞 L)
  have := IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  rw [primesAbove_card, ← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal _ Gal(L/K),
    ← Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal _ Gal(L/K),
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K),
    IsGaloisGroup.card_eq_finrank Gal(L/K) K L]

end B0198.Arithmetic
