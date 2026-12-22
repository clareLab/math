module

public import B0018.Cofactors
public import B0018.DirichletApprox
public import B0018.Discrepancy
public import B0018.DivisorWeights
public import B0018.DyadicBand
public import B0018.HarmonicSums
public import B0018.HyperbolaBand
public import B0018.LargeDenominators
public import B0018.LatticeShear
public import B0018.LogBound
public import B0018.Main
public import B0018.MeanSquare
public import B0018.ProductSieve
public import B0018.ResidueClasses
public import B0018.ResidueInjectiveSieve
public import B0018.ShortDenominators
public import B0018.Statements.Basic
public import B0018.Statements.Main
public import B0018.WindowBound

public section

namespace B0018

theorem R0053 : Statements.RoughCompositeBound :=
  B0018.roughCompositeBound

#print axioms R0053

theorem R0054 : Statements.HalfSieveBound :=
  B0018.halfSieveBound

#print axioms R0054

theorem ChartBound_holds : Statements.ChartBound :=
  B0018.chartBound

#print axioms ChartBound_holds

theorem CofactorCollision_holds : Statements.CofactorCollision :=
  B0018.cofactorCollision

#print axioms CofactorCollision_holds

theorem CompositeCount_holds : Statements.CompositeCount :=
  B0018.compositeCount

#print axioms CompositeCount_holds

end B0018
