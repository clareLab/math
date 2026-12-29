module

public import B0183.Main
public import B0183.Statements.Main

public section

namespace B0183

theorem R0471 : Statements.FreeApproximation :=
  freeApproximation

theorem R0472 : Statements.CompleteApproximation :=
  ⟨adicExpansion, magnusApproximation, principalFreeApproximation, principalSylvester⟩

theorem R0473 : Statements.OpenSubgroupApproximation :=
  openSubgroupApproximation

theorem R0474 : Statements.SeriesApproximation :=
  seriesApproximation

theorem R0475 : Statements.ResidualTransfer :=
  residualTransfer

#print axioms R0471
#print axioms R0472
#print axioms R0473
#print axioms R0474
#print axioms R0475

end B0183
