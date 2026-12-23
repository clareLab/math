module

public import B0075.Polynomial.Main
public import B0075.DegreeReduction.Main
public import B0075.Statements.Main

public section

namespace B0075

universe u v

theorem R0161 : Statements.PolynomialFactorisationOfMorphisms.{u, v} :=
  polynomialFactorisationOfMorphisms

theorem R0162 : Statements.ExactFactorisationOfMorphisms.{u} :=
  exactFactorisationOfMorphisms

#print axioms R0161
#print axioms R0162

end B0075
