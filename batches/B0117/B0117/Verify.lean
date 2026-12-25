module

public import B0117.EvenOrder
public import B0117.Obstruction
public import B0117.PairStep
public import B0117.Statements.Main
public import B0117.TwoBlockRank

public section

namespace B0117

open B0055

theorem R0278 : Statements.ApproximateSymmetrisation :=
  approximateSymmetrisation

theorem R0279 : Statements.EvenOrderCounterexamples :=
  evenOrderCounterexamples

theorem R0280 : Statements.TwoBlockObstruction :=
  twoBlockObstruction

#print axioms R0278
#print axioms R0279
#print axioms R0280

end B0117
