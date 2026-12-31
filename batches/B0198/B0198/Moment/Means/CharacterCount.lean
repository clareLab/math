module

public import B0198.RamifiedCharacters.Arithmetic.AbsoluteCharacters
public import B0198.Moment.Means.PrimeChoices

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists NumberField

variable {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

abbrev UnramifiedCharacters (S : Finset (PrimeIdeal F)) : Type :=
  {θ : Gal(L/F) → ZMod 2 // IsLocallyConstant θ ∧ (∀ g h, θ (g * h) = θ g + θ h) ∧
    ∀ q : PrimeIdeal F, q ∉ S → ∀ g ∈ (primeAbove L q).inertia Gal(L/F), θ g = 0}

theorem finite_unramifiedCharacters (S : Finset (PrimeIdeal F)) :
    Finite (UnramifiedCharacters L S) := by
  let _ : TopologicalSpace B0198.RamifiedCharacters.Binary := ⊥
  have _ : DiscreteTopology B0198.RamifiedCharacters.Binary := ⟨rfl⟩
  have hb := (B0198.RamifiedCharacters.absolute_character_bound F L ∅ S (primeAbove L)
    (Finset.empty_subset S) fun p => B0198.RamifiedCharacters.primeAbove_spec (L := L) p).1
  let ι : UnramifiedCharacters L S →
      B0198.RamifiedCharacters.binaryCharacters
        (B0198.RamifiedCharacters.absoluteInertia S (primeAbove L)) := fun θ =>
    ⟨θ.1, θ.2.1.continuous, θ.2.2.1, fun g ⟨p, hp, hg⟩ => θ.2.2.2 p hp g hg⟩
  refine Finite.of_injective ι fun θ θ' h => ?_
  have e := congrArg Subtype.val h
  exact Subtype.ext e

end B0198.Moment.Means
