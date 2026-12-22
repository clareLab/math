module

public import B0047.Five.Main
public import B0047.Four.Main

@[expose] public section

namespace B0047

theorem five_party_boundary_violation : Statements.FivePartyBoundaryViolation :=
  ⟨five_grouping, isHEI_ineq5, ineq5Left_boundary5, ineq5Right_boundary5⟩

theorem four_party_boundary_violation : Statements.FourPartyBoundaryViolation :=
  ⟨isHEI_ineq4, four_grouping, ineq4_boundary4, boundary4_realisation⟩

end B0047
