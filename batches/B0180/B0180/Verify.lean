module

public import B0180.Lower.Constant
public import B0180.Cover.Orbit
public import B0180.Cover.ConstantUpper
public import B0180.Algorithm.SetupComplete
public import B0180.Statements.Main

public section

open B0041 B0041.Statements

namespace B0180

theorem R0460 : Statements.CommutingCorrectionBounds :=
  commuting_correction_bounds

theorem R0461 : Statements.CommutingCorrectionConstantLower :=
  commuting_correction_constant_lower

theorem R0462 : Statements.CommutingCorrectionPolyTime :=
  Ram.commuting_correction_poly_time

#print axioms R0460
#print axioms R0461
#print axioms R0462

end B0180
