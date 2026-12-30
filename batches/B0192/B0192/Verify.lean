module

public import B0192.Main
public import B0192.Statements.Main

public section

namespace B0192

universe u

theorem R0515 : TreeCombination.{u} :=
  treeCombination

theorem R0516 : LocallyCyclicEdgeCombination.{u} :=
  locallyCyclicEdgeCombination

theorem R0517 : OneRelatorProducts.{u} :=
  oneRelatorProducts

theorem R0518 : ReducibleComplexes.{u} :=
  reducibleComplexes

theorem R0519 : OneRelatorGroups.{u} :=
  oneRelatorGroups

theorem R0520 : LinnellTreeDescent.{u} :=
  linnellTreeDescent

theorem R0521 : SpecialChainAccumulation.{u} :=
  specialChainAccumulation

#print axioms R0515
#print axioms R0516
#print axioms R0517
#print axioms R0518
#print axioms R0519
#print axioms R0520
#print axioms R0521

end B0192
