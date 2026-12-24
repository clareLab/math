module

public import B0081.Monic.Relation
public import B0081.RationalAndLocal
public import B0081.Statements.Main

public section

namespace B0081

universe u

theorem R0182 : Statements.MonicRelation.{u} :=
  monic_relation

theorem R0183 : Statements.RationalAndLocalEquivalence.{u} :=
  rational_and_local_equivalence

#print axioms R0182
#print axioms R0183

end B0081
