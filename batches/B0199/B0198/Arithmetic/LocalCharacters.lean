module

public import B0198.Arithmetic.RaySign

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

abbrev LocalCharacter (S : Finset (PrimeIdeal K)) :=
  CosetGroup (localUnits S) →* Multiplicative (ZMod 2)

variable (hS : outsidePrincipal S) (χ ψ : LocalCharacter S)

noncomputable def localCharacterRay (hS : outsidePrincipal S) (χ : LocalCharacter S) :
    RayCharacter K :=
  signCharacter (finiteModulus S) (fun I => (χ (rayLocalization hS I)).toAdd)
    (fun I J => by rw [map_mul, map_mul, toAdd_mul]) (by
      intro x hx hm hs
      rw [rayLocalization_principal hS x hx hm hs, map_one, toAdd_one])

theorem localCharacterRay_value (I : IntegralIdeal K) (hi : IsCoprime I.val (rayModulus S)) :
    (localCharacterRay hS χ).value I.val = signValue (χ (rayLocalization hS I)).toAdd := by
  unfold localCharacterRay signCharacter
  exact (raySign_apply _ _ _ I).trans (ite_eq_left hi)

theorem localCharacterRay_quadratic : (localCharacterRay hS χ).Quadratic := by
  intro I hi
  rw [localCharacterRay_value hS χ I hi, signValue_sq]

theorem signValue_injective : Function.Injective signValue := by
  have he (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  intro x y
  rcases he x with rfl | rfl <;> rcases he y with rfl | rfl <;> norm_num [signValue]

theorem localCharacterRay_nonprincipal (hχ : χ ≠ 1) : (localCharacterRay hS χ).Nonprincipal := by
  by_contra hn
  apply hχ
  apply MonoidHom.ext
  intro x
  obtain ⟨I, _, hi, rfl⟩ := rayLocalization_surjective hS x
  apply Multiplicative.toAdd.injective
  apply signValue_injective
  have he : (localCharacterRay hS χ).value I.val = 1 :=
    Classical.byContradiction fun h => hn ⟨I, hi, h⟩
  rw [← localCharacterRay_value hS χ I hi, he]
  simp [signValue]

theorem localCharacterRay_distinct (h : χ ≠ ψ) :
    (localCharacterRay hS χ).Distinct (localCharacterRay hS ψ) := by
  by_contra hn
  apply h
  apply MonoidHom.ext
  intro x
  obtain ⟨I, _, hi, rfl⟩ := rayLocalization_surjective hS x
  apply Multiplicative.toAdd.injective
  apply signValue_injective
  rw [← localCharacterRay_value hS χ I hi, ← localCharacterRay_value hS ψ I hi]
  exact Classical.byContradiction fun h => hn ⟨I, hi, hi, h⟩

end B0198.Arithmetic
