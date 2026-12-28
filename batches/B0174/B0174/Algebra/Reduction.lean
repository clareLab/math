module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace B0174

open Order

theorem ringKrullDim_le_of_isIntegral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R := by
  refine krullDim_le_of_strictMono
    (fun P : PrimeSpectrum A => (⟨P.asIdeal.comap (algebraMap R A), inferInstance⟩ :
      PrimeSpectrum R)) fun P Q hPQ => ?_
  have h : P.asIdeal < Q.asIdeal := hPQ
  exact Ideal.IsIntegral.under_lt_under (R := R) h

theorem exists_prime_quotient_dim (R : Type*) [CommRing R] {n : ℕ}
    (hR : (n : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ 𝔭 : Ideal R, 𝔭.IsPrime ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ 𝔭) := by
  obtain ⟨l, hl⟩ := le_krullDim_iff.mp hR
  set 𝔭 := (l 0).asIdeal with h𝔭
  have hle : ∀ i, 𝔭 ≤ (l i).asIdeal := fun i =>
    (l.monotone (Fin.zero_le i) : l 0 ≤ l i)
  refine ⟨𝔭, (l 0).isPrime, ?_⟩
  let f : {P : PrimeSpectrum R // 𝔭 ≤ P.asIdeal} → PrimeSpectrum (R ⧸ 𝔭) := fun P =>
    ⟨P.1.asIdeal.map (Ideal.Quotient.mk 𝔭), Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact P.2)⟩
  have hf : StrictMono f := by
    intro P Q hPQ
    have h1 : P.1.asIdeal < Q.1.asIdeal := hPQ
    show P.1.asIdeal.map (Ideal.Quotient.mk 𝔭) < Q.1.asIdeal.map (Ideal.Quotient.mk 𝔭)
    have hc : ∀ I : Ideal R, 𝔭 ≤ I →
        (I.map (Ideal.Quotient.mk 𝔭)).comap (Ideal.Quotient.mk 𝔭) = I := fun I hI => by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI]
    refine lt_of_le_of_ne (Ideal.map_mono h1.le) fun e => h1.ne ?_
    rw [← hc _ P.2, ← hc _ Q.2, e]
  have hsub : (n : WithBot ℕ∞) ≤ krullDim {P : PrimeSpectrum R // 𝔭 ≤ P.asIdeal} := by
    refine le_krullDim_iff.mpr ⟨⟨l.length, fun i => ⟨l i, hle i⟩, fun i => l.step i⟩, hl⟩
  exact hsub.trans (krullDim_le_of_strictMono f hf)

theorem exists_noether_three (R : Type*) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hR : 3 ≤ ringKrullDim R) :
    ∃ (𝔭 : Ideal R) (_ : 𝔭.IsPrime) (s : ℕ) (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] R ⧸ 𝔭),
      3 ≤ s ∧ Function.Injective g ∧ g.Finite := by
  obtain ⟨𝔭, h𝔭, hdim⟩ := exists_prime_quotient_dim R (n := 3) (by exact_mod_cast hR)
  have := h𝔭
  have : Algebra.FiniteType ℂ (R ⧸ 𝔭) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ 𝔭) (Ideal.Quotient.mkₐ_surjective ℂ 𝔭)
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (R ⧸ 𝔭)
  refine ⟨𝔭, h𝔭, s, g, ?_, hinj, hfin⟩
  let : Algebra (MvPolynomial (Fin s) ℂ) (R ⧸ 𝔭) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (R ⧸ 𝔭) :=
    ⟨fun x => (hfin.to_isIntegral) x⟩
  have h1 := ringKrullDim_le_of_isIntegral (MvPolynomial (Fin s) ℂ) (R ⧸ 𝔭)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field ℂ,
    zero_add] at h1
  have h2 := hdim.trans h1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  exact_mod_cast h2

end B0174
