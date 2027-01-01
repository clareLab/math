module

public import B0208.Witness.LeadingConstant
public import B0208.Controlled.Cost
public import B0208.Corollary
public import B0208.Statements.Main

public section

namespace B0208

theorem R0566 : Statements.SquareRootFactorialEveryTolerance :=
  squareRootFactorialEveryTolerance

theorem R0567 : Statements.ControlledPrecisionCost :=
  controlledPrecisionCost

theorem R0568 : Statements.NoAdditiveLogPrecisionBound :=
  noAdditiveLogPrecisionBound

#print axioms R0566
#print axioms R0567
#print axioms R0568

end B0208
