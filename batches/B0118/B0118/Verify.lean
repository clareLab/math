module

public import B0118.Main
public import B0118.Statements.Main

public section

namespace B0118

theorem R0281 : Statements.InterchangeComparison :=
  interchange_comparison

theorem R0282 : Statements.LinearSizeSparsifier :=
  linear_size_sparsifier

theorem R0283 : Statements.SwapEnergyPowerNotConditionallyNegativeDefinite :=
  swapEnergy_power_not_conditionally_negative_definite

#print axioms R0281
#print axioms R0282
#print axioms R0283

end B0118
