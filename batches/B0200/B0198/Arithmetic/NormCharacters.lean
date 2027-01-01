module

public import B0198.Arithmetic.SplitPrimeNorm
public import B0198.Arithmetic.LocalCharacters
public import B0198.Arithmetic.NonsplitCharacters

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}
variable (hd : Module.finrank K L = 2) (a : Kˣ) (ha : ¬ IsSquare a.val)
variable (hs : IsSquare (algebraMap K L a.val))
variable (hT : ↑T = placesAbove L S) (hc : outsidePrincipal T) (hS : outsidePrincipal S)

@[expose] def trivialOnNorms (a : Kˣ) (χ : LocalCharacter S) : Prop :=
  ∀ b : Kˣ, quadraticNorm a.val b.val → χ (localQuotient S (QuotientGroup.mk b)) = 1

include hd ha hs hT hc in
theorem split_character_value (χ : LocalCharacter S) (hχ : trivialOnNorms a χ)
    (p : PrimeIdeal K) (hp : ¬ nonsplit a (.inl p)) :
    (localCharacterRay hS χ).value p.asIdeal ≠ -1 := by
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  let I := supportIdeal ({p} : Finset (PrimeIdeal K))
  have hi : I.val = p.asIdeal := by simp [I, supportIdeal]
  rw [← hi]
  by_cases hm : IsCoprime I.val (rayModulus S)
  · have hn : p ∉ S := by
      intro h
      have hv : p.asIdeal ∣ rayModulus S :=
        (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (dvd_prod_of_mem _ h)
      rw [hi] at hm
      exact p.prime.not_isUnit (hm.isUnit_of_dvd hv)
    obtain ⟨b, hb, he⟩ := splitPrimeNorm hd a ha hs hT hc p hn hp
    have hu : rayLocalization hS I = localQuotient S (QuotientGroup.mk b) := by
      apply localQuotient_of_generator hS I b
      intro r hr
      rw [he r hr, hi, prime_multiplicity]
      split <;> simp
    rw [localCharacterRay_value hS χ I hm, hu, hχ b hb]
    norm_num [signValue]
  · rw [(localCharacterRay hS χ).vanishes I hm]
    norm_num

include hd ha hs hT hc hS in
theorem unique_norm_character (χ ψ : LocalCharacter S) (hχ : trivialOnNorms a χ)
    (hψ : trivialOnNorms a ψ) (hx : χ ≠ 1) (hy : ψ ≠ 1) : χ = ψ := by
  by_contra h
  refine unique_nonsplit_character a ha _ _ (localCharacterRay_nonprincipal hS χ hx)
    (localCharacterRay_nonprincipal hS ψ hy) (localCharacterRay_quadratic hS χ)
    (localCharacterRay_quadratic hS ψ) ?_ (localCharacterRay_distinct hS χ ψ h)
  exact fun p hp => ⟨split_character_value hd a ha hs hT hc hS χ hχ p hp,
    split_character_value hd a ha hs hT hc hS ψ hψ p hp⟩

end B0198.Arithmetic
