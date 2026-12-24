module

public import B0097.Main
public import B0097.TwoBlocks
public import B0097.Statements.Main

public section

namespace B0097

theorem R0225 : Statements.IntervalPartitionBounds :=
  intervalPartitionBounds

theorem R0226 : Statements.TwoBlocksBounds :=
  twoBlocksBounds

#print axioms R0225
#print axioms R0226

end B0097
