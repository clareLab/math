module

public import B0129.AngleMultiple
public import B0129.DeficitLowerFactor
public import B0129.DeficitUpperBound
public import B0129.QuadraticPerturbation
public import B0129.RayUnionIntervalMonotone
public import B0129.Statements.Main

public section

namespace B0129

theorem R0313 : Statements.BorellDeficitNearOne :=
  borell_deficit_near_one

theorem R0314 : Statements.QuadraticPerturbationLimits :=
  quadratic_perturbation_limits

theorem R0315 : Statements.DeficitUpperConstantSharp :=
  deficit_upper_constant_sharp

theorem R0316 : Statements.DeficitLowerFactorBound :=
  deficit_lower_factor_bound

theorem R0317 : Statements.AngleMultipleDeficitComparison :=
  angle_multiple_deficit_comparison

#print axioms R0313
#print axioms R0314
#print axioms R0315
#print axioms R0316
#print axioms R0317

end B0129
