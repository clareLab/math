module

public import B0078.Main
public import B0078.Quiver.ThreeArrows
public import B0078.Pairs.Shift
public import B0078.Twist.Main
public import B0078.Algebras.Main
public import B0078.Statements.Main

public section

namespace B0078

theorem R0171 : Statements.HomOrderWithoutStableDegeneration :=
  homOrderWithoutStableDegeneration

theorem R0172 : Statements.PairsHomOrderWithoutStableDegeneration :=
  pairsHomOrderWithoutStableDegeneration

theorem R0173 : Statements.CatalyticDegenerations :=
  catalyticDegenerations

theorem R0174 : Statements.ThreeArrowQuivers :=
  threeArrowQuivers

theorem R0175 : Statements.ShiftedPairsAgreeOnFiniteTests :=
  shiftedPairsAgreeOnFiniteTests

theorem R0176 : Statements.KroneckerAgreeOnFiniteTests :=
  kroneckerAgreeOnFiniteTests

theorem R0177 : Statements.ControlledWildAlgebras :=
  Algebras.controlledWildAlgebras

#print axioms R0171
#print axioms R0172
#print axioms R0173
#print axioms R0174
#print axioms R0175
#print axioms R0176
#print axioms R0177

end B0078
