module

public import B0126.Statements.Main
public import B0126.Separation.ScalarDegreeThree
public import B0126.Separation.FirstPrimes
public import B0126.Split.Main
public import B0126.Round.Path
public import B0126.LogRatio.Main

public section

namespace B0126

theorem R0301 : Statements.ScalarSeparationDegreeThree :=
  scalar_separation_degree_three

theorem R0302 : Statements.ScalarRealization :=
  Network.scalar_realization

theorem R0303 : Statements.FirstPrimesScalarDegreeThree :=
  first_primes_scalar_degree_three

theorem R0304 : Statements.RoundCapacity :=
  round_capacity

theorem R0305 : Statements.SeparationLogRatio :=
  LogRatio.log_ratio_separation

#print axioms R0301
#print axioms R0302
#print axioms R0303
#print axioms R0304
#print axioms R0305

end B0126
