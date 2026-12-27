module

public import B0160.Field
public import B0160.FiniteRing
public import B0160.Main
public import B0160.Statements.Main

public section

namespace B0160

theorem R0389 : Statements.AverageImageFiniteAbelian :=
  average_image_bounds_finite_abelian

theorem R0390 : Statements.AverageImageFiniteGroups :=
  average_image_bounds_finite_groups

theorem R0391 : Statements.UniformImageFiniteOrder :=
  uniform_image_finite_order_finite_ring

theorem R0392 : Statements.AverageRankFiniteGroups :=
  average_rank_finite_groups

#print axioms R0389
#print axioms R0390
#print axioms R0391
#print axioms R0392

end B0160
