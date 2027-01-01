module

public import B0198.Arithmetic.InvariantValuations

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

theorem sUnitNormKernel (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hT : ↑T = placesAbove L S) (hc : outsidePrincipal S)
    (x : Lˣ) (hx : x ∈ sUnits T) (hn : Algebra.norm K x.val = 1) :
    ∃ z : Lˣ, z ∈ sUnits T ∧ x.val * σ z.val = z.val := by
  obtain ⟨y, hy⟩ := exists_conjugate_quotient hσ hu ha hs x hn
  let b := Units.map (Algebra.norm K : L →* K) y
  have he (q : PrimeIdeal L) (hq : q ∉ T) :
      q.valuation L (σ y.val) = q.valuation L y.val := by
    have e := congrArg (q.valuation L) hy
    rw [map_mul, ord_valuation, (mem_sUnits T x).mp hx q hq, neg_zero, exp_zero, one_mul] at e
    exact e
  have hdiv (p : PrimeIdeal K) (hp : p ∉ S) : (↑(2 : ℕ) : ℤ) ∣ ord p b := by
    obtain ⟨q, hq⟩ := exists_above L p
    have hh := mt (hS p) hp
    push Not at hh
    rw [Nat.cast_ofNat, ← even_iff_two_dvd]
    exact even_ord_norm_of_invariant hσ hu hq hh.1 ha hs hh.2 y
      (he q (mt (above_mem_iff hT hq).mp hp))
  obtain ⟨u, h⟩ := hc.exists_sUnit 2 b hdiv
  obtain ⟨c, hc'⟩ := (squareClass_eq u.val b).mp h
  let w := Units.map (algebraMap K L : K →* L) c
  refine ⟨y / w, ?_, ?_⟩
  · rw [mem_sUnits]
    intro q hq
    have hv : q.valuation L (algebraMap K L u.val.val) = 1 := by
      have hh := (mem_sUnits T _).mp ((mem_sUnits_extension hT u.val).mpr u.property) q hq
      change q.valuation L (Units.map (algebraMap K L : K →* L) u.val).val = 1
      rw [ord_valuation, hh, neg_zero, exp_zero]
    have hb : algebraMap K L b.val = y.val * σ y.val := norm_conjugate hσ hu _
    rw [hc', Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at hb
    have hv' := congrArg (q.valuation L) hb
    rw [map_mul, hv, one_mul, map_pow, map_mul, he q hq, ← sq] at hv'
    change q.valuation L w.val ^ 2 = _ at hv'
    rw [ord_valuation, ord_valuation, ← exp_nsmul, ← exp_nsmul, exp_inj,
      nsmul_eq_mul, nsmul_eq_mul] at hv'
    have hw : ord q y = ord q w := by omega
    rw [ord, map_div, toAdd_div]
    unfold ord at hw
    omega
  · rw [Units.val_div_eq_div_val]
    change x.val * σ (y.val / algebraMap K L c.val) = y.val / algebraMap K L c.val
    rw [map_div₀, σ.commutes, ← mul_div_assoc, hy]

end B0198.Arithmetic
