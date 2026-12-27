module

public import B0151.Main
public import B0151.Statements.Main

public section

namespace B0151

theorem R0367 : Statements.FinDimStrategiesUndecidable :=
  finDimStrategiesUndecidable

theorem R0368 : Statements.CommutingStrategiesCoREComplete :=
  commutingStrategiesCoREComplete

#print axioms R0367
#print axioms R0368

end B0151
