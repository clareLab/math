module

public import B0042.Commutator
public import B0042.Statements.Main

public section

namespace B0042

theorem R0095 : Statements.EntropyDropDefeatsSmoothing :=
  overlap_le_of_entropy_drop

theorem R0096 : Statements.ModularCommutatorDefeatsSmoothing :=
  overlap_le_of_modular_commutator

#print axioms R0095
#print axioms R0096

end B0042
