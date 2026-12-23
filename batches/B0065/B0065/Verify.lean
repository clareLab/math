module

public import B0065.Main
public import B0065.Statements.Main

public section

namespace B0065

universe u

theorem R0137 : Statements.AbelianGroupPolynomialStability :=
  abelian_group_polynomial_stability

theorem R0138 : Statements.AbelianGroupLinearStability :=
  abelian_group_linear_stability

theorem R0139 : Statements.AbelianGroupExponentOptimal :=
  abelian_group_exponent_optimal

theorem R0140 : Statements.FlexibleCommutingLowerBound.{u} :=
  flexible_commuting_lower_bound

#print axioms R0137
#print axioms R0138
#print axioms R0139
#print axioms R0140

end B0065
