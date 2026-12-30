module

public import B0191.Groups.Common
public import B0191.Hyperlinear.Bounds
public import B0191.Hyperlinear.Tests
public import B0191.Statements.Main

public section

namespace B0191

universe u v w

theorem R0510 : Statements.ElementaryGroupObstruction.{v,w} :=
  elementaryGroupObstruction

theorem R0511 : Statements.CommonNonhyperlinearGroups.{u,v,w} :=
  commonNonhyperlinearGroups

theorem R0512 : Statements.WeightedResolventEstimates :=
  weightedResolventEstimates

theorem R0513 : Statements.UnitaryApproximation :=
  unitaryApproximation

theorem R0514 : Statements.ResolventTraceIdentity.{u} :=
  resolventTraceIdentity

#print axioms R0510
#print axioms R0511
#print axioms R0512
#print axioms R0513
#print axioms R0514

end B0191
