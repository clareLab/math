module

public import B0085.Classify
public import B0085.Statements.Main

public section

namespace B0085

theorem R0189 : Statements.FidelityBoundOfSmoothedEntropies :=
  fidelity_bound_of_smoothed

theorem R0190 : Statements.ChainSmoothing :=
  chain_smoothing

theorem R0191 : Statements.ChainClassification :=
  chain_classification

#print axioms R0189
#print axioms R0190
#print axioms R0191

end B0085
