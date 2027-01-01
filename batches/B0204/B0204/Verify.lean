module

public import B0204.TotallyReal
public import B0204.CommutativeEndomorphisms
public import B0204.Statements.Main
public import B0198.Moment.Generating

public section

namespace B0204

theorem R0556 : Statements.TotallyRealSelmerExcess :=
  totallyRealSelmerExcess B0198.Moment.generatingClasses

theorem R0557 : Statements.CommutativeSelmerComponents :=
  commutativeSelmerComponents B0198.Moment.generatingClasses

#print axioms R0556
#print axioms R0557

end B0204
