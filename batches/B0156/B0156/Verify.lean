module

public import B0156.Classification
public import B0156.Comparison.ExchangeComparison
public import B0156.Reduction.NonRedundancyComparison
public import B0156.Statements.Main

public section

namespace B0156

theorem R0380 : Statements.SparsifierSizeClassification :=
  sparsifierSizeClassification

theorem R0381 : Statements.SparsificationVersusNonRedundancy :=
  sparsificationVersusNonRedundancy

theorem R0382 : Statements.BiasedExchangeComparison :=
  biasedExchangeComparison

#print axioms R0380
#print axioms R0381
#print axioms R0382

end B0156
