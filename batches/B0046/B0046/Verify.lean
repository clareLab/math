module

public import B0046.Main
public import B0046.Statements.Main

public section

namespace B0046

theorem R0102 : Statements.SynchronousRoundsStabilise :=
  synchronous_rounds_stabilise

theorem R0103 : Statements.OperatorIteratesStabilise :=
  operator_iterates_stabilise

#print axioms R0102
#print axioms R0103

end B0046
