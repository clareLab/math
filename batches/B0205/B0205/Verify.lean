module

public import B0205.Main
public import B0205.Statements.Main

public section

namespace B0205

universe u v w x

theorem R0558 : Statements.TwistedRankApproximation.{u, v, w} :=
  twisted_rank_approximation

theorem R0559 : Statements.GreatestSylvesterMatrixRank.{u, v, w, x} :=
  greatest_sylvester_matrix_rank

theorem R0560 : Statements.PermutationRankApproximation.{u, v} :=
  permutation_rank_approximation

#print axioms R0558
#print axioms R0559
#print axioms R0560

end B0205
