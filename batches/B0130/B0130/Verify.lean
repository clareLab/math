module

public import B0130.Barycentre
public import B0130.Comparison
public import B0130.Monotonicity
public import B0130.Statements.Main

public section

namespace B0130

theorem R0318 : Statements.BorellDeficitMonotonicityFailure :=
  borell_deficit_monotonicity_failure

theorem R0319 : Statements.BorellDeficitComparisonFactor :=
  fun _ _ _ _ _ _ hA hu hb hr hrρ hρ ↦
    noiseStability_deficit_le_sqrt hA hu hb hr hrρ hρ

theorem R0320 : Statements.BarycentreDeficitBound :=
  barycentre_deficit_bound_and_optimality

#print axioms R0318
#print axioms R0319
#print axioms R0320

end B0130
