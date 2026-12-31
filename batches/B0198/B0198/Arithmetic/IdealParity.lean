module

public import B0198.Arithmetic.SupportIdeal
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

def isOutsideSquarefree (S : Finset (PrimeIdeal K)) (I : IntegralIdeal K) : Prop :=
  Squarefree I.val ∧ IsCoprime I.val (rayModulus S)

theorem isOutsideSquarefree.multiplicity_le {I : IntegralIdeal K}
    (hi : isOutsideSquarefree S I) (p : PrimeIdeal K) : multiplicity p.asIdeal I.val ≤ 1 := by
  by_contra! h
  have hf := FiniteMultiplicity.of_prime_left p.prime (nonZeroDivisors.coe_ne_zero I)
  have hd : p.asIdeal ^ 2 ∣ I.val := hf.pow_dvd_iff_le_multiplicity.mpr h
  rw [sq] at hd
  exact p.prime.not_isUnit (hi.1 _ hd)

theorem isOutsideSquarefree.multiplicity_zero {I : IntegralIdeal K}
    (hi : isOutsideSquarefree S I) (p : PrimeIdeal K) (hp : p ∈ S) :
    multiplicity p.asIdeal I.val = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  intro hd
  have hn := IsCoprime.prod_right_iff.mp hi.2 p hp
  have h : IsCoprime I.val p.asIdeal := (IsCoprime.pow_right_iff (Nat.succ_pos _)).mp hn
  exact p.prime.not_isUnit (h.isRelPrime hd (dvd_refl _))

noncomputable def generatorClass (hS : outsidePrincipal S) (I : IntegralIdeal K) :
    SquareClass K := QuotientGroup.mk (outsideGenerator hS I)

theorem generatorClass_injective (hS : outsidePrincipal S) {I J : IntegralIdeal K}
    (hi : isOutsideSquarefree S I) (hj : isOutsideSquarefree S J)
    (he : outsideParity S (generatorClass hS I) = outsideParity S (generatorClass hS J)) :
    I = J := by
  have hm (p : PrimeIdeal K) : multiplicity p.asIdeal I.val = multiplicity p.asIdeal J.val := by
    by_cases hp : p ∈ S
    · rw [hi.multiplicity_zero p hp, hj.multiplicity_zero p hp]
    have h := congrFun he ⟨p, hp⟩
    change valuationParity p (QuotientGroup.mk _) = valuationParity p (QuotientGroup.mk _) at h
    rw [valuationParity_mk, valuationParity_mk, ord_outsideGenerator hS I p hp,
      ord_outsideGenerator hS J p hp] at h
    have hc := Multiplicative.ofAdd.injective h
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    change (2 : ℤ) ∣ _ at hc
    rw [← even_iff_two_dvd, Int.even_iff] at hc
    have := hi.multiplicity_le p
    have := hj.multiplicity_le p
    omega
  apply Subtype.ext
  exact (Ideal.finprod_heightOneSpectrum_pow_multiplicity
    (nonZeroDivisors.coe_ne_zero I)).symm.trans ((finprod_congr fun p => by rw [hm p]).trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity (nonZeroDivisors.coe_ne_zero J)))

theorem exists_outsideIdeal (hS : outsidePrincipal S)
    (ht : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) (a : SquareClass K) :
    ∃ I : IntegralIdeal K, isOutsideSquarefree S I ∧
      outsideParity S (generatorClass hS I) = outsideParity S a ∧
      idealNorm I = (discriminantNorm a : ℝ) * localWeight S (localize S a) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨_, s, hs, he⟩ := discriminantSupport K S ht x
  have hd : Disjoint s S := disjoint_left.mpr fun p hp => ((hs p).mp hp).1
  refine ⟨supportIdeal s, ⟨squarefree_supportIdeal s, coprime_supportIdeal hd⟩,
    outsideParity_supportIdeal hS s x (fun p hp => (hs p).trans (and_iff_right hp)), ?_⟩
  exact (norm_supportIdeal s).trans he.symm

end B0198.Arithmetic
