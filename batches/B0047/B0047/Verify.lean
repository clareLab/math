module

public import B0047.Main
public import B0047.Statements.Main

public section

namespace B0047

theorem R0104 : Statements.FivePartyBoundaryViolation :=
  five_party_boundary_violation

theorem R0105 : Statements.FourPartyBoundaryViolation :=
  four_party_boundary_violation

#print axioms R0104
#print axioms R0105

end B0047
