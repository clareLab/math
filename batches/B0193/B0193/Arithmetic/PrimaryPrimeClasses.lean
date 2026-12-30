module

public import B0193.Arithmetic.PrimaryFrobenius
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Ideal.GoingUp

public section

open NumberField
open scoped nonZeroDivisors

namespace B0193

theorem primary_prime_classes : Statements.PrimaryPrimeClasses := by
  intro p hp K _ _ S hs x
  let A := ClassGroup (𝓞 K)
  obtain ⟨a, m, hm, ha⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := A)).ne' p hp.out.ne_one
  have hc : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hm).symm
  have hpow (z : A) : z ^ m ∈ PrimaryClasses p K := by
    refine CommGroup.mem_primaryComponent.mpr ⟨a, ?_⟩
    rw [← pow_mul, mul_comm, ← ha, pow_card_eq_one']
  have hi (I : Ideal (𝓞 K)) : ∀ h : I ∈ (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 (⟨I, h⟩ : (Ideal (𝓞 K))⁰) ^ m ∈ S := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact (mem_nonZeroDivisors_iff_ne_zero.mp h rfl).elim
    | h₂ I h =>
      have he : I = 1 := (Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm
      subst I
      intro h
      change ClassGroup.mk0 (1 : (Ideal (𝓞 K))⁰) ^ m ∈ S
      rw [map_one, one_pow]
      exact S.one_mem
    | h₃ I J hI hJ ih =>
      intro _
      let i : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
      let j : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ.ne_zero⟩
      change ClassGroup.mk0 (j * i) ^ m ∈ S
      rw [map_mul, mul_pow]
      exact S.mul_mem (hs j ((Ideal.isPrime_of_prime hJ).isMaximal hJ.ne_zero) m (hpow _))
        (ih i.property)
  obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.property
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime
    ((hc.pow_right n).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hn))
  have hx : x.val ^ m ∈ S := by
    obtain ⟨I, he⟩ := ClassGroup.mk0_surjective x.val
    rw [← he]
    exact hi I.val I.property
  exact hk ▸ S.pow_mem hx k

theorem prime_prolongation (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (v : Ideal (𝓞 K)) (hv : v.IsMaximal) :
    ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧ v = P.comap (integerEmbedding K Ω) := by
  let A := integralClosure ℤ Ω
  let f := integerEmbedding K Ω
  let : Algebra (𝓞 K) A := f.toAlgebra
  let : Algebra.IsIntegral (𝓞 K) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  have hi : Function.Injective f := by
    intro x y h
    have he : (f x).val = (f y).val := congrArg Subtype.val h
    exact RingOfIntegers.ext ((algebraMap K Ω).injective he)
  have hk : RingHom.ker f ≤ v := by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le
  obtain ⟨P, hp, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) v hk
  exact ⟨P, hp, he.symm⟩

theorem primary_artin_ext {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    {e : OrdinaryQuotient p K Ω ≃* PrimaryClasses p K} (he : IsPrimaryArtinInverse e)
    {D : Type} [Group D] (f g : OrdinaryQuotient p K Ω →* D)
    (h : ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (σ : Ω ≃ₐ[K] Ω),
      IsAbsoluteFrobenius P σ → ∀ v : (Ideal (𝓞 K))⁰, v.val = P.comap (integerEmbedding K Ω) →
      ∀ c : ℕ, ClassGroup.mk0 v ^ c ∈ PrimaryClasses p K →
        f (QuotientGroup.mk (σ ^ c)) = g (QuotientGroup.mk (σ ^ c))) : f = g := by
  let b := (PrimaryClasses p K).subtype.comp e.toMonoidHom
  let S := (f.eqLocusM g).map b
  have hs : ∀ v : (Ideal (𝓞 K))⁰, v.val.IsMaximal → ∀ c : ℕ,
      ClassGroup.mk0 v ^ c ∈ PrimaryClasses p K → ClassGroup.mk0 v ^ c ∈ S := by
    intro v hv c hc
    obtain ⟨P, hP, hp⟩ := prime_prolongation K Ω v.val hv
    obtain ⟨σ, hσ⟩ := (absolute_frobenius K Ω P).1
    exact ⟨_, h P σ hσ v hp c hc, he P σ hσ v hp c hc⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy, ey⟩ := primary_prime_classes p K S hs (e x)
  have hxy : y = x := e.injective (Subtype.ext ey)
  subst y
  exact hy

theorem unique_primary_artin : Statements.UniquePrimaryArtin := by
  intro p hp K Ω _ _ _ _ _
  obtain ⟨e, he⟩ := primary_frobenius p K Ω
  refine ⟨e, he, fun u hu => ?_⟩
  have h := primary_artin_ext hu u.toMonoidHom e.toMonoidHom
    (fun P _ σ hσ v hv c hc => Subtype.ext
      ((hu P σ hσ v hv c hc).trans (he P σ hσ v hv c hc).symm))
  exact MulEquiv.ext fun x => DFunLike.congr_fun h x

end B0193
