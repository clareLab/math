module

public import B0155.Small.CycleFourComparison
public import B0155.Small.AtMostThree
public import B0155.Prism.Comparison
public import B0155.Labelled.TraceBound
public import B0155.Statements.Main

public section

namespace B0155

theorem R0377 : Statements.CycleFourCounterexample :=
  ⟨cycle_four_counterexample, no_smaller_unit_counterexample⟩

theorem R0378 : Statements.PrismCounterexample :=
  prism_counterexample

theorem R0379 : Statements.InterchangeVersusExclusion :=
  labelled_cost randomTranspositionTraceBound

#print axioms R0377
#print axioms R0378
#print axioms R0379

end B0155
