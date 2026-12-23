module

public import B0073.BravermanHe.Main
public import B0073.Separation.Characteristic

public section

universe u

namespace B0073

theorem R0154 : Statements.GirthBound.{u} :=
  girth_bound

theorem R0155 : Statements.WeightedGirthBound.{u} :=
  weighted_girth_bound

theorem R0156 : Statements.BravermanHeCapacity.{u} :=
  BravermanHe.braverman_he_capacity

theorem R0157 : Statements.CharacteristicSeparation.{u} :=
  characteristic_separation

#print axioms R0154
#print axioms R0155
#print axioms R0156
#print axioms R0157

end B0073
