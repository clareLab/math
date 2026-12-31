module

public import B0198.Arithmetic.LocalSquareClassBound
public import B0198.Arithmetic.ReciprocityOfSquareClasses

public section

namespace B0198.Arithmetic

theorem quadraticReciprocity : Statements.QuadraticReciprocity := by
  intro K _ _ a b
  exact ⟨finiteHilbertSupport K a b,
    reciprocity_of_squareClasses (fun S _ => localSquareClassBound S) a b⟩

theorem normRelations : Statements.NormRelations :=
  normRelations_of_global quadraticReciprocity

theorem quadraticRayCharacter : Statements.QuadraticRayCharacter :=
  quadraticRayCharacter_of_reciprocity quadraticReciprocity

end B0198.Arithmetic
