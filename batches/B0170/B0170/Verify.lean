module

public import B0170.Main
public import B0170.Statements.Main

public section

namespace B0170

theorem R0429 : Statements.SingleInequalityThreshold :=
  single_inequality_threshold

theorem R0430 : Statements.RobustFivePartyViolation :=
  five_party_violation_open_set

#print axioms R0429
#print axioms R0430

end B0170
