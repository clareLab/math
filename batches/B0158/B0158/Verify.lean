module

public import B0158.Transfer
public import B0158.ChainDependence
public import B0158.Statements.Main

public section

namespace B0158

theorem R0385 : Statements.HomologyGrowthTransfer :=
  homologyGrowthTransfer

theorem R0386 : Statements.NullityHomologyGrowth :=
  nullityHomologyGrowth

theorem R0387 : Statements.ChainDependenceEqualGaps :=
  chainDependenceEqualGaps

#print axioms R0385
#print axioms R0386
#print axioms R0387

end B0158
