module

public import B0166.Cone.ShortLength
public import B0166.Examples.ThreeDimensional
public import B0166.Frobenius.Main
public import B0166.Semigroup.Classification
public import B0166.Semigroup.SixthPowerBound
public import B0166.SevenDimensional

public section

namespace B0166

theorem power_subspace_dimension : Statements.PowerSubspaceDimension :=
  ⟨powerSubspaceBound, shortLengthBound, perfectFieldCriterion, missingRootPlane⟩

theorem power_spaces_above_bound : Statements.PowerSpacesAboveBound := by
  refine ⟨?_, threeDimensionalPowerSpaces⟩
  intro F _ _ h2
  obtain ⟨μ, W, _, -, hμ, hvan, -, -, hW, -, hWp, -, hlt, -⟩ := sevenDimensionalAlgebra F h2
  exact ⟨μ, W, hμ, hvan, hW, hWp, hlt⟩

theorem root_subspace_dimension : Statements.RootSubspaceDimension := by
  refine ⟨frobeniusRootBound, ?_⟩
  intro F _ _ h2
  obtain ⟨μ, W, U, -, hμ, hvan, -, hUW, hW, hU, hWp, hUr, -, hlt⟩ := sevenDimensionalAlgebra F h2
  exact ⟨μ, W, U, hμ, hvan, hW, hWp, fun x hx => ((hUW x).mp hx).1, hU, hUr, hlt⟩

theorem semigroup_span_powers : Statements.SemigroupSpanPowers :=
  ⟨fixedFieldClassification.1, fixedFieldClassification.2, positiveCharacteristicClassification,
    signedSixthPowers.2.1, signedSixthPowers.2.2⟩

end B0166
