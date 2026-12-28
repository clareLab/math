module

public import B0173.Sparsification.WeightClasses

@[expose] public section

namespace B0173

theorem entangledRangeUpperBound : EntangledRangeUpperBound :=
  entangledRangeUpperBound_of_biasedBipartite biasedBipartiteSparsification

theorem entangledRangeClassification : Statements.EntangledRangeClassification :=
  entangledRangeClassification_of_upperBound entangledRangeUpperBound

theorem explicitClassification : Statements.ExplicitClassification :=
  explicitClassification_of_upperBound entangledRangeUpperBound

theorem sparsificationVersusNonRedundancy : Statements.SparsificationVersusNonRedundancy :=
  sparsificationVersusNonRedundancy_of_upperBound entangledRangeUpperBound

end B0173
