module

public import B0152.BravermanHe.Main
public import B0152.Separation.Main
public import B0152.Statements.Main

public section

namespace B0152

universe u

theorem R0369 : Statements.PrimeCharacteristicsSeparation.{u} :=
  prime_characteristics_separation

theorem R0370 : Statements.BravermanHeExactCapacity.{u} :=
  BravermanHe.braverman_he_exact_capacity

#print axioms R0369
#print axioms R0370

end B0152
