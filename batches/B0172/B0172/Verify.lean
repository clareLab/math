module

public import B0172.Main
public import B0172.Statements.Main

public section

namespace B0172

theorem R0432 : Statements.ThreeLabelFormula :=
  three_label_formula

theorem R0433 : Statements.ThreeLabelReduction :=
  kernel_clustering_near_identity

theorem R0434 : Statements.PropellerStability :=
  propeller_stability

#print axioms R0432
#print axioms R0433
#print axioms R0434

end B0172
