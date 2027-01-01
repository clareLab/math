module

public import B0206.Main
public import B0206.Statements.Main

public section

namespace B0206

theorem R0561 : Statements.UniversalCarnotTarget :=
  universal_carnot_target

theorem R0562 : Statements.CarnotTargetsOfTypeOrCotypeTwo :=
  carnot_targets_of_type_or_cotype_two

theorem R0563 : Statements.ReflexiveTargetsForCarnotLattices :=
  reflexive_targets_for_carnot_lattices

theorem R0564 : Statements.ForestInterpolationBounds :=
  forest_interpolation_bounds

#print axioms R0561
#print axioms R0562
#print axioms R0563
#print axioms R0564

end B0206
