module

public import B0198.Arithmetic.NonsplitParity
public import B0198.Arithmetic.NonsplitCharacters

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (a : Kˣ) (S : Finset (PrimeIdeal K))

theorem nonsplitParity_principal
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (x : 𝓞 K) (hx : x ≠ 0) (hm : x - 1 ∈ rayModulus S)
    (hs : ∀ σ : K →+* ℝ, 0 < σ x.val) :
    nonsplitParity a S (principalIdeal x hx) =
      ∑ᶠ v, hilbertSymbol a (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx)) v := by
  let b := Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx)
  let f := nonsplitMultiplicity a S (principalIdeal x hx)
  have he (p : PrimeIdeal K) : hilbertSymbol a b (.inl p) = f p := by
    by_cases hp : p ∈ S
    · have h : ¬ nonsplit b (.inl p) := by
        apply not_not.mpr
        exact localSquareCriterion K p x (Ideal.le_of_dvd
          (Finset.dvd_prod_of_mem _ hp : p.asIdeal ^
            (2 * (ord p (Units.mk0 2 (by simp))).toNat + 1) ∣ rayModulus S) hm)
      rw [hilbertSymbol, ite_eq_left (localNorm_of_square_right _ _ _ h)]
      simp [f, nonsplitMultiplicity, hp]
    have ht := mt (hS p) hp
    push Not at ht
    rw [hilbertSymbol_odd a p ht.1 ht.2]
    rw [show ord p b = _ from ord_integral p x hx]
    simp [f, nonsplitMultiplicity, hp, principalIdeal]
  have hi (v : InfinitePlace K) : hilbertSymbol a b (.inr v) = 0 := by
    have h : ¬ nonsplit b (.inr v) := not_not.mpr (infinitePlace_square v x.val hs)
    exact ite_eq_left (localNorm_of_square_right _ _ _ h)
  let U := (nonsplitMultiplicity_finite a S (principalIdeal x hx)).toFinset
  have hu : Function.support f ⊆ U := fun p hp => (Set.Finite.mem_toFinset _).mpr hp
  have hv : Function.support (hilbertSymbol a b) ⊆
      ↑(U.image (Sum.inl : PrimeIdeal K → Place K)) := by
    rintro (p | v) h
    · exact mem_image.mpr ⟨p, hu (fun e => h ((he p).trans e)), rfl⟩
    · exact False.elim (h (hi v))
  rw [nonsplitParity, finsum_eq_sum_of_support_subset f hu,
    finsum_eq_sum_of_support_subset _ hv, sum_image Sum.inl_injective.injOn]
  exact sum_congr rfl fun p _ => (he p).symm

universe u

theorem quadraticRayCharacter_of_reciprocity (h : Statements.QuadraticReciprocity.{u}) :
    Statements.QuadraticRayCharacter.{u} := by
  intro K _ _ a ha S hS
  have hp (x : 𝓞 K) (hx : x ≠ 0) (hm : x - 1 ∈ (finiteModulus S).val)
      (hs : ∀ σ : K →+* ℝ, 0 < σ x.val) : nonsplitParity a S (principalIdeal x hx) = 0 :=
    (nonsplitParity_principal a S hS x hx hm hs).trans (h K a _).2
  let χ := signCharacter (finiteModulus S) (nonsplitParity a S) (nonsplitParity_mul a S) hp
  have he (I : IntegralIdeal K) (hi : IsCoprime I.val χ.modulus.val) :
      χ.value I.val = signValue (nonsplitParity a S I) :=
    (raySign_apply _ _ (nonsplitParity_mul a S) I).trans (ite_eq_left hi)
  have hc (p : PrimeIdeal K) (hp : p ∉ S) :
      IsCoprime (supportIdeal {p}).val χ.modulus.val :=
    coprime_supportIdeal (disjoint_singleton_left.mpr hp)
  have hv (p : PrimeIdeal K) (hp : p ∉ S) :
      χ.value p.asIdeal = if nonsplit a (.inl p) then -1 else 1 := by
    have e := he _ (hc p hp)
    rw [nonsplitParity_prime a S p hp] at e
    simpa [supportIdeal, signValue] using e
  refine ⟨χ, ?_, fun I hi => by rw [he I hi, signValue_sq], rfl, hv⟩
  obtain ⟨p, h₁, h₂⟩ := exists_nonsplit_outside a ha S
  refine ⟨_, hc p h₁, ?_⟩
  norm_num [supportIdeal, hv p h₁, h₂]

end B0198.Arithmetic
