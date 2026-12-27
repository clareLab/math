module

public import B0164.DegreeFactor
public import B0164.Main
public import B0164.Statements.Main

public section

namespace B0164

universe u

theorem R0405 : Statements.NilpotentCentralizerDistanceExact.{u} :=
  nilpotentCentralizerDistanceExact

theorem R0406 : Statements.InvertibleNilpotentCentralizerDistanceExact.{u} :=
  invertibleNilpotentCentralizerDistanceExact

theorem R0407 : Statements.CentralizerDistanceDegreeLowerBound.{u} :=
  centralizerDistanceDegreeLowerBound

theorem R0408 : Statements.BlockDiagonalCommutingDistance.{u} :=
  blockDiagonalCommutingDistance

#print axioms R0405
#print axioms R0406
#print axioms R0407
#print axioms R0408

end B0164
