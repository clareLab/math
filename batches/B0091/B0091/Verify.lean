module

public import B0091.Integral.Main
public import B0091.Integral.Cyclic
public import B0091.Statements.Main

public section

namespace B0091

universe u v w

theorem R0210 : Statements.IntegralNearAdditiveFiniteGroups.{u, v, w} :=
  integral_near_additive_finite_groups

theorem R0211 : Statements.IntegralNearAdditiveCyclic :=
  integral_near_additive_cyclic

#print axioms R0210
#print axioms R0211

end B0091
