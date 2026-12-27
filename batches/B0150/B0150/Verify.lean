module

public import B0150.Cost.Family
public import B0150.FixedBasis.Lower
public import B0150.Statements.Main

public section

namespace B0150

theorem R0365 : Statements.CoefficientCost :=
  coefficientCost

theorem R0366 : Statements.FixedLocalBasesEntropy :=
  fixedLocalBasesEntropy

#print axioms R0365
#print axioms R0366

end B0150
