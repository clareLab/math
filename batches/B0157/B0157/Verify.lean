module

public import B0157.Main
public import B0157.Statements.Main

public section

namespace B0157

universe u

theorem R0383 : Statements.KroneckerProductRankClassification.{u} :=
  kronecker_product_rank_classification

theorem R0384 : Statements.UpperTriangularKroneckerRankDeficit.{u} :=
  upper_triangular_rank_deficit

#print axioms R0383
#print axioms R0384

end B0157
