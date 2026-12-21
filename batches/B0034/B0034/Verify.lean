module

public import B0034.Main
public import B0034.Statements.Main

public section

namespace B0034

universe u

theorem R0076 : Statements.TwoBasesPairing.{u} :=
  two_bases_pairing

theorem R0077 : Statements.FewMinorsNearMonomial.{u} :=
  few_minors_near_monomial

theorem R0078 : Statements.HeightNearMonomial.{u} :=
  height_near_monomial

#print axioms R0076
#print axioms R0077
#print axioms R0078

end B0034
