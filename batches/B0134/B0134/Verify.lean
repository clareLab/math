module

public import B0134.Main
public import B0134.Statements.Main

public section

namespace B0134

universe u

theorem R0327 : Statements.ReducedRelationsStability.{u} :=
  reduced_relations_stability

theorem R0328 : Statements.MultiplicationTableModulus.{u} :=
  multiplication_table_modulus

theorem R0329 : Statements.SquareZeroDecompositionBound.{u} :=
  ⟨square_zero_decomposition_bound, preprojective_decomposition_bound⟩

theorem R0330 : Statements.SquareZeroCommutantDistance.{u} :=
  square_zero_commutant_distance

#print axioms R0327
#print axioms R0328
#print axioms R0329
#print axioms R0330

end B0134
