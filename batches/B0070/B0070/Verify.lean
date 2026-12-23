module

public import B0070.Interpolation.Comparison
public import B0070.Robust.Complement
public import B0070.Statements.Main

public section

namespace B0070

theorem R0149 : Statements.BorellDeficitComparison :=
  borell_deficit_comparison

theorem R0150 : Statements.RobustNoiseStability :=
  robust_noise_stability

#print axioms R0149
#print axioms R0150

end B0070
