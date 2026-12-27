module

public import B0145.FourFactors.Main
public import B0145.Modulus.Main
public import B0145.Statements.Main

public section

namespace B0145

universe u

theorem R0355 : Statements.FourFactorThresholds :=
  FourFactors.fourFactorThresholds

theorem R0356 : Statements.ExplicitModulus.{u} :=
  Modulus.explicitModulus

#print axioms R0355
#print axioms R0356

end B0145
