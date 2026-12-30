module

public import B0193.Arithmetic.OrdinaryIntersection
public import B0193.Arithmetic.FiniteUnramified
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

public section

open NumberField

namespace B0193

private theorem rational_rank (E : Type) [Field E] [CharZero E] [a : Algebra ℚ E]
    [FiniteDimensional ℚ E] [IsGalois ℚ E] (h : ∀ g ∈ ordinaryRelations ℚ E, g = 1) :
    Module.finrank ℚ E = 1 := by
  have he : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst a
  let : NumberField E := NumberField.of_module_finite ℚ E
  have : Algebra.FormallyUnramified (𝓞 ℚ) (𝓞 E) :=
    (finite_unramified ℚ E).mp fun g hg => h g (.inl hg)
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := by
    apply Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 ℚ))
    intro x
    obtain ⟨z, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    exact ⟨z, (eq_intCast Rat.ringOfIntegersEquiv.symm z).symm⟩
  have : Algebra.FormallyUnramified ℤ (𝓞 E) :=
    Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (𝓞 E)
  have hr : Module.finrank ℚ E = 1 := by
    by_contra hn
    obtain ⟨P, _, hu⟩ := exists_not_isUnramifiedAt_int (K := E) (𝒪 := 𝓞 E) hn
    exact hu inferInstance
  exact hr

theorem rational_unramified : Statements.RationalUnramified := by
  intro p hp Ω _ _ _
  rw [ordinary_intersection p ℚ Ω]
  apply top_unique
  apply le_iInf
  rintro ⟨E, hE, hG, _, _, h⟩
  have hr := @rational_rank E _ _ E.algebra' hE hG h
  change ⊤ ≤ E.fixingSubgroup
  rw [IntermediateField.finrank_eq_one_iff.mp hr, IntermediateField.fixingSubgroup_bot]

end B0193
