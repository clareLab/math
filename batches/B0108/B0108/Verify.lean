module

public import B0108.Main
public import B0108.Statements.Main

public section

namespace B0108

theorem R0251 : Statements.CocycleReduction :=
  cocycle_reduction

theorem R0252 : Statements.CocycleEntropyBound :=
  cocycle_entropy_bound

#print axioms R0251
#print axioms R0252

end B0108
