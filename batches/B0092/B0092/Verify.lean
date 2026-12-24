module

public import B0092.Main
public import B0092.Statements.Main

public section

namespace B0092

universe u v

theorem R0212 : Statements.NearMinimalHeight.{u} :=
  near_minimal_height

theorem R0213 : Statements.SoficRankModels.{u, v} :=
  sofic_rank_models

theorem R0214 : Statements.OrthogonalNearSignedPerm :=
  orthogonal_near_signed_perm

theorem R0215 : Statements.SoficRationalOrthogonal.{u} :=
  sofic_rational_orthogonal

#print axioms R0212
#print axioms R0213
#print axioms R0214
#print axioms R0215

end B0092
