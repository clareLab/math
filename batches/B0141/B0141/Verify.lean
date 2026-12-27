module

public import B0141.Main
public import B0141.Simultaneous
public import B0141.SquarefreeValues
public import B0141.Statements.Main

public section

namespace B0141

theorem R0343 : Statements.PrimitiveDivisorDensity :=
  primitiveDivisorDensity

theorem R0344 : Statements.SimultaneousPrimitiveDivisors :=
  simultaneousPrimitiveDivisors

theorem R0345 : Statements.SquarefreeFewFactors :=
  squarefreeFewFactors

#print axioms R0343
#print axioms R0344
#print axioms R0345

end B0141
