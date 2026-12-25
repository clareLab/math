module

public import B0124.Concentration.BandConcentration
public import B0124.Simplex.Optimality
public import B0124.Statements.Main

public section

namespace B0124

theorem R0298 : Statements.SmallSetBandConcentration :=
  smallSetBandConcentration

theorem R0299 : Statements.SimplexAsymptoticOptimality :=
  simplexAsymptoticOptimality_of_smallSetBandConcentration R0298

#print axioms R0298
#print axioms R0299

end B0124
