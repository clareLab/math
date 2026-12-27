module

public import B0153.FiniteTests
public import B0153.Statements.Main

public section

namespace B0153

theorem R0371 : Statements.KroneckerAgreeOnTestFamilies :=
  kroneckerAgreeOnTestFamilies

theorem R0372 : Statements.ControlledWildAlgebrasTestFamilies :=
  controlledWildAlgebrasTestFamilies

theorem R0373 : Statements.ShiftedPairsAgreeOnTestFamilies :=
  shiftedPairsAgreeOnTestFamilies

#print axioms R0371
#print axioms R0372
#print axioms R0373

end B0153
