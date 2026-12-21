module

public import B0033.Group
public import B0033.Main
public import B0033.Statements.Main

public section

namespace B0033

universe u v w w'

theorem R0074 : Statements.NearAdditiveIntegers.{u, v, w} :=
  near_additive_integers

theorem R0075 : Statements.NearAdditiveFiniteGroups.{u, v, w, w'} :=
  near_additive_finite_groups

#print axioms R0074
#print axioms R0075

end B0033
