module

public import B0154.General.LinearDeficit
public import B0154.Parity.Equivalence
public import B0154.Parity.Main
public import B0154.Statements.Main

public section

namespace B0154

theorem R0374 : SharpDeficitForcesInducedMatchings :=
  sharp_deficit_forces_induced_matchings

theorem R0375 : SharpDeficitEquivalence :=
  sharp_deficit_equivalence

theorem R0376 : LinearDeficitForcesInducedMatchings :=
  linear_deficit_quantitative

#print axioms R0374
#print axioms R0375
#print axioms R0376

end B0154
