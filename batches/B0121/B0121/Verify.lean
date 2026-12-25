module

public import B0121.Hypergraph.Main
public import B0121.Increment.Main
public import B0121.Statements.Main

public section

namespace B0121

theorem R0292 : Statements.HypergraphIncidenceBound :=
  hypergraph_incidence_bound

theorem R0293 : Statements.IntrinsicVolumeIncrement :=
  intrinsic_volume_increment

theorem R0294 : Statements.OrthogonalIntrinsicVolumeIncrement :=
  orthogonal_intrinsic_volume_increment

theorem R0295 : Statements.FourPointIntrinsicVolume :=
  four_point_intrinsic_volume

#print axioms R0292
#print axioms R0293
#print axioms R0294
#print axioms R0295

end B0121
