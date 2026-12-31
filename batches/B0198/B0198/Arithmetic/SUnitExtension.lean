module

public import B0198.Arithmetic.QuadraticConjugation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

@[expose] public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped Classical WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

theorem above_mem_iff (hT : ↑T = placesAbove L S) {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)) : q ∈ T ↔ p ∈ S := by
  rw [← Finset.mem_coe, hT]
  constructor
  · rintro ⟨r, hr, hq⟩
    rwa [show p = r from HeightOneSpectrum.ext (h.2.1.trans hq.2.1.symm)]
  · exact fun hp => ⟨p, hp, h⟩

theorem exists_above (L : Type*) [Field L] [NumberField L] [Algebra K L] (p : PrimeIdeal K) :
    ∃ q : PrimeIdeal L, q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := by
  obtain ⟨x⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  obtain ⟨q, rfl⟩ := (HeightOneSpectrum.equivPrimesOver (𝓞 L) p.prime.ne_zero).surjective x
  exact ⟨q.val, q.val.isPrime, (Ideal.liesOver_iff_dvd_map q.val.isPrime.ne_top).mpr q.property⟩

theorem ord_extension {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)) (x : Kˣ) :
    ord q (Units.map (algebraMap K L : K →* L) x) =
      (q.asIdeal.ramificationIdx (𝓞 K) : ℤ) * ord p x := by
  have := h.2
  have he := valuation_liesOver L p q x.val
  change _ = q.valuation L (Units.map (algebraMap K L : K →* L) x).val at he
  rw [ord_valuation, ord_valuation, ← exp_nsmul, exp_inj, nsmul_eq_mul, mul_neg,
    neg_inj] at he
  exact he.symm

theorem mem_sUnits_extension (hT : ↑T = placesAbove L S) (x : Kˣ) :
    Units.map (algebraMap K L : K →* L) x ∈ sUnits T ↔ x ∈ sUnits S := by
  rw [mem_sUnits, mem_sUnits]
  constructor
  · intro hx p hp
    obtain ⟨q, hq⟩ := exists_above L p
    have he := hx q (mt (above_mem_iff hT hq).mp hp)
    rw [ord_extension hq] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (Ideal.ramificationIdx_pos (𝓞 K) q.asIdeal).ne')
  · intro hx q hq
    let p := under (𝓞 K) q
    have h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := ⟨q.isPrime, ⟨rfl⟩⟩
    rw [ord_extension h, hx p (mt (above_mem_iff hT h).mpr hq), mul_zero]

omit [NumberField K] in
theorem valuation_conjugate_one (σ : Gal(L/K)) (q r : PrimeIdeal L)
    (hr : r.asIdeal = q.asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv))
    (x : L) (hx : r.valuation L x = 1) : q.valuation L (σ x) = 1 := by
  obtain ⟨n, d, h⟩ := r.exists_primeCompl_mul_eq_of_integer x hx.le
  have hd : r.valuation L (algebraMap (𝓞 L) L d.val) = 1 :=
    (valuation_eq_one_iff_notMem r).mpr d.property
  have hn := congrArg (r.valuation L) h
  rw [map_mul, hx, hd, one_mul, eq_comm, valuation_eq_one_iff_notMem] at hn
  have he (z : 𝓞 L) (hz : z ∉ r.asIdeal) :
      q.valuation L (σ (algebraMap (𝓞 L) L z)) = 1 := by
    rw [hr] at hz
    exact (valuation_eq_one_iff_notMem q (r :=
      RingOfIntegers.mapRingEquiv σ.toRingEquiv z)).mpr hz
  have ht := congrArg (fun y => q.valuation L (σ y)) h
  rw [map_mul, map_mul, he d.val d.property, he n hn, mul_one] at ht
  exact ht

theorem mem_sUnits_conjugate (hT : ↑T = placesAbove L S) (σ : Gal(L/K))
    (x : Lˣ) (hx : x ∈ sUnits T) :
    Units.map (σ : L →* L) x ∈ sUnits T := by
  rw [mem_sUnits] at hx ⊢
  intro q hq
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let r : PrimeIdeal L := ⟨q.asIdeal.comap e, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : (q.asIdeal.comap e).IsMaximal)
      (RingOfIntegers.not_isField L)⟩
  let p := under (𝓞 K) q
  have h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := ⟨q.isPrime, ⟨rfl⟩⟩
  have hr : r.asIdeal ∈ p.asIdeal.primesOver (𝓞 L) := by
    refine ⟨r.isPrime, ⟨?_⟩⟩
    ext z
    change algebraMap (𝓞 K) (𝓞 L) z ∈ q.asIdeal ↔ e (algebraMap (𝓞 K) (𝓞 L) z) ∈ q.asIdeal
    rw [show e (algebraMap (𝓞 K) (𝓞 L) z) = algebraMap (𝓞 K) (𝓞 L) z from
      RingOfIntegers.ext (σ.commutes z.val)]
  have he := valuation_conjugate_one σ q r rfl x.val (by
    rw [ord_valuation, hx r (mt (above_mem_iff hT hr).mp (mt (above_mem_iff hT h).mpr hq)),
      neg_zero, exp_zero])
  change q.valuation L (Units.map (σ : L →* L) x).val = 1 at he
  rwa [ord_valuation, exp_eq_one, neg_eq_zero] at he

end B0198.Arithmetic
