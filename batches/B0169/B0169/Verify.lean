module

public import B0169.PartitionRankAtMost
public import B0169.Statements.Main

public section

namespace B0169

theorem R0424 : Statements.LinearSymmetrisedProducts :=
  symmetrisedProductsBound_linear

theorem R0425 : Statements.LinearNonclassicalPolynomialRank :=
  rankBound_linear

theorem R0426 : Statements.LinearRankOfLinearDecompositions :=
  rankBound_of_linearDecompositions

theorem R0427 : Statements.ExplicitSymmetrisedProducts :=
  symmetrisedProducts_explicit

theorem R0428 : Statements.ExplicitNonclassicalPolynomialRank :=
  rankBound_explicit

#print axioms R0424
#print axioms R0425
#print axioms R0426
#print axioms R0427
#print axioms R0428

end B0169
