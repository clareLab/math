module

public import B0148.LowerBound
public import B0148.Statements.Main

public section

namespace B0148

theorem R0360 : Statements.LaminarSmoothingSumBound :=
  laminar_smoothing_sum_bound

theorem R0361 : Statements.PureSmoothingSumBound :=
  pure_smoothing_sum_bound

theorem R0362 : Statements.SmoothingDistanceLowerBound :=
  smoothing_distance_lower_bound

#print axioms R0360
#print axioms R0361
#print axioms R0362

end B0148
