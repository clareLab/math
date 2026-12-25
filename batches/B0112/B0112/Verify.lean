module

public import B0112.Main
public import B0112.Statements.Main
public import B0112.Transfer
public import B0112.Uniform

public section

namespace B0112

universe u

theorem R0260 : Statements.QuotientsRankStableUniformly.{u} :=
  quotientsRankStableUniformly

theorem R0261 : Statements.QuotientsRankStable.{u} :=
  quotientsRankStable

theorem R0262 : Statements.QuotientsSameSizeRankStableIff.{u} :=
  quotientsSameSizeRankStableIff

#print axioms R0260
#print axioms R0261
#print axioms R0262

end B0112
