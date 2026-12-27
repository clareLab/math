module

public import B0162.LowerSide
public import B0162.MinRankDoesNotBound
public import B0162.FaceTheorems
public import B0162.DegreeBound
public import B0162.OptimalExponent
public import B0162.LinearCoverBound
public import B0162.UniformHashing
public import B0162.Statements.Main

public section

namespace B0162

theorem R0396 : Statements.SolutionDensityByMinRank :=
  ⟨lower_side, min_rank_does_not_bound⟩

theorem R0397 : Statements.FaceMatrices :=
  ⟨face_matrices, log_over_log_log⟩

theorem R0398 : Statements.DegreeBound :=
  ⟨degree_bound, optimal_exponent⟩

theorem R0399 : Statements.LinearCover :=
  linear_cover

theorem R0400 : Statements.UniformHashing :=
  uniform_hashing

#print axioms R0396
#print axioms R0397
#print axioms R0398
#print axioms R0399
#print axioms R0400

end B0162
