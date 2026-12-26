module

public import B0139.Minors.Count
public import B0139.Minors.Elementary

@[expose] public section

namespace B0139

universe v

open Statements in
def ElementaryGeneratorsManyMinors : Prop :=
  (elementaryGenerators ℤ).Finite ∧ Subgroup.closure (elementaryGenerators ℤ) = ⊤ ∧
    RankModelsNeedManyMinors.{0, v} _ (elementaryGenerators ℤ) ∧
    (∀ ℓ : ℕ, ℓ.Prime → (elementaryGenerators (ZMod ℓ)).Finite ∧
      Subgroup.closure (elementaryGenerators (ZMod ℓ)) = ⊤ ∧
      RankModelsNeedManyMinors.{0, v} _ (elementaryGenerators (ZMod ℓ))) ∧
    ∀ (k : Type v) [Field k] (m : ℕ) (σ : B0062.Statements.V → Equiv.Perm (Fin m)), σ 1 = 1 →
      ∀ g ∈ elementaryGenerators ℤ,
        B0034.Statements.minorCount (blockSubstitution k σ
          ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
            Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) = 20 ^ m ∧
        ∀ I J, B0034.Statements.minor (blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J ≠ 0 →
          B0034.Statements.minor (blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J = 1 ∨
          B0034.Statements.minor (blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J = -1

theorem elementaryGeneratorsManyMinors : ElementaryGeneratorsManyMinors.{v} := by
  have hZ : ∀ c : ℤ, ∃ z : ℤ, (z : ℤ) = c := fun c => ⟨c, Int.cast_id⟩
  refine ⟨elementaryGenerators_finite ℤ, closure_elementaryGenerators ℤ hZ,
    nonSoficRankModelsManyMinors.{0, v} _ _ (elementaryGenerators_finite ℤ)
      (closure_elementaryGenerators ℤ hZ) (B0062.linearSoficNotSofic.{0}).2.2.2.2.2,
    fun ℓ hℓ => ?_, fun k _ m σ hσ g hg => elementaryGenerators_minors k m σ hσ g hg⟩
  have hR : ∀ c : ZMod ℓ, ∃ z : ℤ, (z : ZMod ℓ) = c := fun c => ZMod.intCast_surjective c
  exact ⟨elementaryGenerators_finite _, closure_elementaryGenerators _ hR,
    nonSoficRankModelsManyMinors.{0, v} _ _ (elementaryGenerators_finite _)
      (closure_elementaryGenerators _ hR) (B0062.linearSoficNotSoficFiniteField.{0} ℓ hℓ).2.2.2⟩

end B0139
