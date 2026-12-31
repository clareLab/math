module

public import B0198.RamifiedCharacters.Arithmetic.RamificationDivisibility
public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
public import B0198.RamifiedCharacters.Arithmetic.PowerClassBound

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic IntermediateField

theorem unramified_character_bound : Statements.UnramifiedCharacterBound := by
  classical
  intro K L _ _ _ _ _ _ _ S T h U
  have h2 : (2 : K) ≠ 0 := by norm_num
  obtain ⟨e, spec⟩ := quadratic_kummer K L h2
  obtain ⟨fin, bound⟩ := power_class_bound K 2 (by decide) S T h
  have mem (χ : U) : ∃ a : Kˣ, QuotientGroup.mk a = e χ.val ∧
      ∀ p : PrimeIdeal K, p ∉ T → ((2 : ℕ) : ℤ) ∣ ord p a := by
    obtain ⟨a, z, hz, he⟩ := quadratic_generator h2 χ.val
    refine ⟨a, ((spec χ.val a).mpr ⟨z, hz, he⟩).symm, ?_⟩
    intro p hp
    obtain ⟨E, hE, kill, w, hw, hw'⟩ := χ.property p hp
    have hzE : z ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact (mem_fixedField_iff E.fixingSubgroup z).mpr fun g hg => (he g).mpr (kill g hg)
    have sq : (⟨z, hzE⟩ : E) ^ 2 = algebraMap K E a.val := Subtype.ext hz
    exact (ramification_divisibility K E p w hw 2 (by decide) a ⟨_, sq⟩).2
      (by rw [hw']; decide)
  let f (χ : U) : powerClasses K 2 T := ⟨e χ.val, mem χ⟩
  have inj : Function.Injective f :=
    fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))
  exact ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans bound⟩

end B0198.RamifiedCharacters
