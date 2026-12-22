module

public import B0050.Main
public import B0050.Statements.Main

public section

namespace B0050

universe u

theorem R0109 : Statements.CommutingApproximation.{u} :=
  commutingApproximation

theorem R0110 : Statements.InvertibleCommutingApproximation.{u} :=
  invertibleCommutingApproximation

theorem R0111 : Statements.OneSidedRankInstability.{u} :=
  oneSidedRankInstability

#print axioms R0109
#print axioms R0110
#print axioms R0111

end B0050
