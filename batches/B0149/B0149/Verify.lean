module

public import B0149.Main
public import B0149.Statements.Main

public section

namespace B0149

theorem R0363 : Statements.ControlledUnitaryCosts :=
  controlled_unitary_costs

theorem R0364 : Statements.QutritControlledCosts :=
  qutrit_controlled_costs

#print axioms R0363
#print axioms R0364

end B0149
