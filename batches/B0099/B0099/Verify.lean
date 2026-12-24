module

public import B0099.Main
public import B0099.Statements.Main

public section

namespace B0099

universe u

theorem R0230 : Statements.CommutingPairRankDistance.{u} :=
  commutingPairRankDistance

theorem R0231 : Statements.NilpotentCentralizerDistance.{u} :=
  nilpotentCentralizerDistance

theorem R0232 : Statements.FiltrationCompatibleCommutingPairs.{u} :=
  filtrationCompatibleCommutingPairs

#print axioms R0230
#print axioms R0231
#print axioms R0232

end B0099
