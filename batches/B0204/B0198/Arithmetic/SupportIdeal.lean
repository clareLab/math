module

public import B0198.Arithmetic.RayLocalization
public import B0198.Arithmetic.DiscriminantSupport
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset IsDedekindDomain
open scoped nonZeroDivisors Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

noncomputable def supportIdeal (s : Finset (PrimeIdeal K)) : IntegralIdeal K :=
  ⟨∏ p ∈ s, p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero)⟩

theorem primeIdeal_coprime {p q : PrimeIdeal K} (h : p ≠ q) :
    IsCoprime p.asIdeal q.asIdeal := by
  let := p.isMaximal
  let := q.isMaximal
  exact Ideal.isCoprime_of_isMaximal (fun he => h (HeightOneSpectrum.ext he))

theorem squarefree_supportIdeal (s : Finset (PrimeIdeal K)) :
    Squarefree (supportIdeal s).val := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · exact fun _ _ _ _ h => (primeIdeal_coprime h).isRelPrime
  · exact fun p _ => p.prime.irreducible.squarefree

theorem coprime_supportIdeal {s : Finset (PrimeIdeal K)} (h : Disjoint s S) :
    IsCoprime (supportIdeal s).val (rayModulus S) := by
  apply IsCoprime.prod_left
  intro p hp
  apply IsCoprime.prod_right
  intro q hq
  have hn : p ≠ q := fun he => disjoint_left.mp h hp (he.symm ▸ hq)
  exact (primeIdeal_coprime hn).pow_right

theorem multiplicity_supportIdeal (p : PrimeIdeal K) (s : Finset (PrimeIdeal K)) :
    multiplicity p.asIdeal (supportIdeal s).val = if p ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [supportIdeal]
  | @insert q s hq ih =>
    have he : (supportIdeal (insert q s)).val = q.asIdeal * (supportIdeal s).val :=
      prod_insert hq
    have hn := nonZeroDivisors.coe_ne_zero (supportIdeal (insert q s))
    rw [he] at hn ⊢
    rw [multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime hn),
      prime_multiplicity, ih]
    by_cases h : p = q
    · subst q
      simp [hq]
    · simp [h]

theorem norm_supportIdeal (s : Finset (PrimeIdeal K)) :
    idealNorm (supportIdeal s) = ∏ p ∈ s, primeNorm p := by
  simp [idealNorm, supportIdeal, map_prod, primeNorm]

theorem outsideParity_supportIdeal (hS : outsidePrincipal S) (s : Finset (PrimeIdeal K))
    (x : Kˣ) (hs : ∀ p : PrimeIdeal K, p ∉ S → (p ∈ s ↔ ¬ Even (ord p x))) :
    outsideParity S (QuotientGroup.mk (outsideGenerator hS (supportIdeal s))) =
      outsideParity S (QuotientGroup.mk x) := by
  funext p
  change valuationParity p.val (QuotientGroup.mk _) = valuationParity p.val (QuotientGroup.mk _)
  rw [valuationParity_mk, valuationParity_mk, ord_outsideGenerator hS _ p.val p.property,
    multiplicity_supportIdeal]
  apply congrArg Multiplicative.ofAdd
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := hs p.val p.property
  rw [Int.even_iff] at he
  change (2 : ℤ) ∣ _
  rw [← even_iff_two_dvd, Int.even_iff]
  split
  · rename_i h
    have := he.mp h
    norm_num
    omega
  · rename_i h
    have := not_not.mp (mt he.mpr h)
    norm_num
    omega

theorem rayLocalization_surjective (hS : outsidePrincipal S)
    (ξ : CosetGroup (localUnits S)) :
    ∃ I : IntegralIdeal K, Squarefree I.val ∧ IsCoprime I.val (rayModulus S) ∧
      rayLocalization hS I = ξ := by
  obtain ⟨η, rfl⟩ := cosetHom_surjective (localUnits S) ξ
  obtain ⟨a, rfl⟩ := surjectiveLocalization K S η
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  let s := (ord_support_finite x).toFinset.filter fun p => p ∉ S ∧ ¬ Even (ord p x)
  have hs (p : PrimeIdeal K) : p ∈ s ↔ p ∉ S ∧ ¬ Even (ord p x) := by
    rw [show s = _ from rfl, mem_filter, Set.Finite.mem_toFinset]
    exact and_iff_right_of_imp fun h hz => h.2 (by simp [hz])
  refine ⟨supportIdeal s, squarefree_supportIdeal s, coprime_supportIdeal ?_, ?_⟩
  · exact disjoint_left.mpr fun p hp => ((hs p).mp hp).1
  · exact localQuotient_eq (outsideParity_supportIdeal hS s x fun p hp =>
      (hs p).trans (and_iff_right hp))

end B0198.Arithmetic
