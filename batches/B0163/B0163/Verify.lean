module

public import B0163.Abelian.Countable
public import B0163.VirtuallyAbelian.Main
public import B0163.Classification.Main
public import B0163.Powers.Main
public import B0163.Statements.Main

public section

namespace B0163

universe u v

theorem R0401 : Statements.AbelianUniformRankStable.{u, v} :=
  abelian_uniform_rank_stable

theorem R0402 : Statements.VirtuallyAbelianUniformRankStable.{u, v} :=
  virtually_abelian_uniform_rank_stable

theorem R0403 : Statements.VirtuallyAbelianIffUniformRankStable.{u, v} :=
  virtually_abelian_iff_uniform_rank_stable

theorem R0404 : Statements.PowersOfAlmostCommuting.{u} :=
  powers_of_almost_commuting

#print axioms R0401
#print axioms R0402
#print axioms R0403
#print axioms R0404

end B0163
