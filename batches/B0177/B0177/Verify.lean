module

public import B0177.Envelope.Factorization
public import B0177.MatrixTest.Prime
public import B0177.Profile.Regular
public import B0177.Rank.Extension
public import B0177.Statements.Main

public section

namespace B0177

universe u v

theorem R0453 : Statements.RegularRealization.{u, v} :=
  regularRealization

theorem R0454 : Statements.EpicFactorization.{u} :=
  epicFactorization

theorem R0455 : Statements.MatrixInequality.{u} :=
  matrixInequality

theorem R0456 : Statements.RegularExtensions.{u} :=
  regularExtensions

#print axioms R0453
#print axioms R0454
#print axioms R0455
#print axioms R0456

end B0177
