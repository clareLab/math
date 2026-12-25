module

public import B0115.Main
public import B0115.Statements.Main

public section

namespace B0115

theorem R0271 : Statements.QuantitativeStrongInverseFailsPrimeField :=
  quantitativeStrongInverseFailsPrimeField

theorem R0272 : Statements.QuantitativeStrongInverseFailsPrimeSquare :=
  quantitativeStrongInverseFailsPrimeSquare

theorem R0273 : Statements.RandomTranslatesPrimeField :=
  fun p _ k hk => ⟨translateBoundPrimeField p k hk, translateRecoveryPrimeField p k hk⟩

theorem R0274 : Statements.RandomTranslatesPrimeSquare :=
  fun p _ k hk => ⟨translateBoundPrimeSquare p k hk, translateRecoveryPrimeSquare p k hk⟩

#print axioms R0271
#print axioms R0272
#print axioms R0273
#print axioms R0274

end B0115
