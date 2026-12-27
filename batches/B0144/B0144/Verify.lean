module

public import B0144.SqrtBound
public import B0144.BoundedCycleLengths
public import B0144.ShortCycles
public import B0144.Statements.Main

public section

namespace B0144

theorem R0352 : Statements.SqrtCycleLengthBound :=
  sqrtCycleLengthBound

theorem R0353 : Statements.BoundedCycleLengths :=
  boundedCycleLengths

theorem R0354 : Statements.SeparatedShortCycleConstants :=
  separatedShortCycleConstants

#print axioms R0352
#print axioms R0353
#print axioms R0354

end B0144
