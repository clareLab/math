module

public import B0198.Arithmetic.ConjugateValuations
public import B0198.Arithmetic.PrimeSplitting

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum Finset
open scoped Classical

theorem exists_conjugate_prime {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L]
    {p : PrimeIdeal K} {q : PrimeIdeal L} (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L))
    (σ : Gal(L/K)) :
    ∃ r : PrimeIdeal L, r.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) ∧
      r.asIdeal = q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv) := by
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let r : PrimeIdeal L := ⟨q.asIdeal.comap e, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : (q.asIdeal.comap e).IsMaximal)
      (RingOfIntegers.not_isField L)⟩
  have hr : r.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := by
    refine ⟨r.isPrime, ⟨h.2.1.trans ?_⟩⟩
    ext z
    change algebraMap (𝓞 K) (𝓞 L) z ∈ q.asIdeal ↔ e (algebraMap (𝓞 K) (𝓞 L) z) ∈ q.asIdeal
    rw [show e (algebraMap (𝓞 K) (𝓞 L) z) = algebraMap (𝓞 K) (𝓞 L) z from
      RingOfIntegers.ext (σ.commutes z.val)]
  exact ⟨r, hr, rfl⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable {p : PrimeIdeal K} {q : PrimeIdeal L} {a : Kˣ}
variable (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ)
variable (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L))
variable (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))

include hσ hu h ha hs in
theorem valuation_norm_lt_one_iff (hn : nonsplit a (.inl p)) (x : L) :
    p.valuation K (Algebra.norm K x) < 1 ↔ q.valuation L x < 1 := by
  have he := valuation_extension_lt h (x := Algebra.norm K x) (y := 1)
  rw [map_one (algebraMap K L), map_one, map_one, norm_conjugate hσ hu, map_mul,
    ← (nonsplit_iff_valuation_eq hσ hu h ha hs).mp hn x, ← sq] at he
  rw [← he, ← one_pow 2 (M := WithZero (Multiplicative ℤ))]
  exact pow_lt_pow_iff_left₀ zero_le zero_le (by decide)

omit [FiniteDimensional K L] [IsGalois K L] in
include hσ hu h in
theorem valuation_eq_of_fixed_prime
    (he : q.asIdeal = q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv)) :
    ∀ x : L, q.valuation L x = q.valuation L (σ x) := by
  let v := q.valuation L
  have hl (x : L) : v (σ x) ≤ v x := by
    by_contra! hh
    have hp : 0 < v (σ x) := zero_le.trans_lt hh
    obtain ⟨t, ht⟩ := p.valuation_surjective K (v (σ x))
    have := h.2
    have ht' := valuation_liesOver L p q t
    rw [ht] at ht'
    let n := q.asIdeal.ramificationIdx (𝓞 K)
    have ht0 : v (algebraMap K L t) ≠ 0 := ht' ▸ (pow_ne_zero _ hp.ne')
    have h1 : v ((σ x) ^ n / algebraMap K L t) = 1 := by
      rw [map_div₀, map_pow, ht', div_self ht0]
    have h2 := valuation_conjugate_one σ q q he
      _ h1
    rw [map_div₀ σ, map_pow, σ.commutes, conjugation_sq hσ hu, map_div₀, map_pow,
      div_eq_iff ht0, one_mul, ← ht'] at h2
    exact (pow_lt_pow_left₀ hh zero_le (Ideal.ramificationIdx_pos (𝓞 K) q.asIdeal).ne').ne h2
  exact fun x => le_antisymm (by simpa only [conjugation_sq hσ hu] using hl (σ x)) (hl x)

include ha hs in
theorem quadraticPrimeFiber (p : PrimeIdeal K) (hd : Module.finrank K L = 2) :
    (primesAbove L p).card + (if nonsplit a (.inl p) then 1 else 0) = 2 := by
  obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
  obtain ⟨q, hq⟩ := exists_above L p
  have hm (r : PrimeIdeal L) : r ∈ primesAbove L p ↔ r.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) :=
    (mem_primesAbove p r).trans (primeBelow_eq_iff p r)
  have hq' := (hm q).mpr hq
  split
  · rename_i hn
    have he : primesAbove L p = {q} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hq', fun r hr => ?_⟩
      apply HeightOneSpectrum.ext
      ext z
      rw [← valuation_lt_one_iff_mem (K := L), ← valuation_lt_one_iff_mem (K := L)]
      exact (valuation_norm_lt_one_iff hσ hu ((hm r).mp hr) ha hs hn _).symm.trans
        (valuation_norm_lt_one_iff hσ hu hq ha hs hn _)
    simp [he]
  · rename_i hn
    have hl := primesAbove_card_le K L p
    have hp := card_pos.mpr (show (primesAbove L p).Nonempty from ⟨q, hq'⟩)
    have hne : (primesAbove L p).card ≠ 1 := by
      intro he
      apply hn
      apply nonsplit_of_valuation_eq hu hq ha hs
      apply valuation_eq_of_fixed_prime hσ hu hq
      obtain ⟨r, hr, e⟩ := exists_conjugate_prime hq σ
      exact (congrArg HeightOneSpectrum.asIdeal
        (card_le_one.mp he.le q hq' r ((hm r).mpr hr))).trans e
    omega

end B0198.Arithmetic
