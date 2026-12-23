module

public import B0074.NearAdditive.Main
public import B0074.Petersen
public import B0074.Statements.Main

public section

namespace B0074

universe u v w

theorem R0158 : Statements.PrismOperatorSolutions :=
  prism_operator_solutions

theorem R0159 : Statements.PetersenPrismOperatorSolutions :=
  petersen_prism_operator_solutions

theorem R0160 : Statements.NearAdditiveIntegers.{u, v, w} :=
  near_additive_integers

#print axioms R0158
#print axioms R0159
#print axioms R0160

end B0074
