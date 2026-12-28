module

public import B0173.Classification.DirectedCuts
public import B0173.Classification.Sizes
public import B0173.Classification.LinearNonRedundancy
public import B0173.Comparison.Exchange
public import B0173.Statements.Main

public section

namespace B0173

theorem R0435 : Statements.ExactSizes :=
  exactSizes

theorem R0436 : Statements.WeightedSparsification :=
  weightedSparsification

theorem R0437 : Statements.ExchangeEnergyBounds :=
  exchangeEnergyBounds

theorem R0438 : Statements.DirectedCutBounds :=
  directedCutBounds

#print axioms R0435
#print axioms R0436
#print axioms R0437
#print axioms R0438

end B0173
