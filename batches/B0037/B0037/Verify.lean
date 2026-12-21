module

public import B0037.Main
public import B0037.Testing
public import B0037.NoLimit
public import B0037.Statements.Main
public import B0037.Statements.Counterexample

public section

namespace B0037

universe u v w w₁ w₂

theorem R0082 : Statements.EpsCloseFiniteFields.{u, v, w} :=
  eps_close_finite_fields

theorem R0083 : Statements.CommonMapKernel.{u, v, w} :=
  common_map_kernel

theorem R0084 : Statements.HyperfiniteByRanks.{u, v, w₁, w₂} :=
  hyperfinite_by_ranks

theorem R0085 : Statements.StableTestable.{u, v, w} :=
  stable_testable

theorem R0086 : Statements.AmenableRankAlgebraCounterexample.{u, w} :=
  amenable_rank_algebra_counterexample

#print axioms R0082
#print axioms R0083
#print axioms R0084
#print axioms R0085
#print axioms R0086

end B0037
