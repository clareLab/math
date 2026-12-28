module

public import B0174.Stability
public import B0174.Statements.Main

public section

namespace B0174

universe u

theorem R0439 : Statements.RationalTriplesFar.{u} :=
  rationalTriplesFar

theorem R0440 : Statements.AbelianLieRankObstruction.{u} :=
  exists_far_family

theorem R0441 : Statements.ZkNotRankStableAnyPresentation.{u} :=
  zkNotRankStableAnyPresentation

theorem R0442 : Statements.CommutativeAlgebraRankObstruction.{u} :=
  commutativeAlgebraRankObstruction

theorem R0443 : Statements.IntegerTriplesFar.{u} :=
  integerTriplesFar

theorem R0444 : Statements.GraphHeightThreshold.{u} :=
  graphHeightThreshold

theorem R0445 : Statements.MonomialRankStability :=
  monomialRankStability

#print axioms R0439
#print axioms R0440
#print axioms R0441
#print axioms R0442
#print axioms R0443
#print axioms R0444
#print axioms R0445

end B0174
