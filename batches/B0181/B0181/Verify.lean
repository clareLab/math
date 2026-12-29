module

public import B0181.CharacteristicSets
public import B0181.Statements.Main

public section

namespace B0181

theorem R0463 : Statements.CofiniteFlockSets :=
  exists_cofinite_flock

theorem R0464 : Statements.FlockSpectra :=
  flock_spectra_and_linear_sets

theorem R0465 : Statements.OrderCharacteristicSets :=
  order_characteristic_sets

theorem R0466 : Statements.CyclicCharacteristicSets :=
  cyclic_characteristic_sets

#print axioms R0463
#print axioms R0464
#print axioms R0465
#print axioms R0466

end B0181
