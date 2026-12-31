module

public import B0195.Criterion.Main
public import B0195.Criterion.Witnesses
public import B0195.Examples.AwayThree
public import B0195.Examples.IntegerChain

public section

namespace B0195

theorem R0531 : CoinductionEntropyCriterion :=
  coinduction_entropy_criterion

theorem R0532 : CoinductionEntropyWitnesses :=
  coinduction_entropy_witnesses

theorem R0533 : CoinducedEntropyObstruction :=
  coinduced_entropy_obstruction

theorem R0534 : CongruenceChainCounterexample :=
  congruence_chain_counterexample

theorem R0535 : AwayThreeCounterexample :=
  away_three_counterexample

#print axioms R0531
#print axioms R0532
#print axioms R0533
#print axioms R0534
#print axioms R0535

end B0195
