module

public import B0009.Allocation
public import B0009.Basic
public import B0009.BatchBounds
public import B0009.BatchReplay
public import B0009.BlockTree
public import B0009.CachedReplay
public import B0009.ConditionalRow
public import B0009.Cumulative
public import B0009.CumulativeCurve
public import B0009.CumulativeGain
public import B0009.DownloadCost
public import B0009.DownloadMeter
public import B0009.DownloadWindow
public import B0009.GrowingCache
public import B0009.LocalBatch
public import B0009.LocalResolution
public import B0009.PebbleExtraction
public import B0009.PebbleTransfer
public import B0009.PebbleUpper
public import B0009.PebbleWindow
public import B0009.Pebbling
public import B0009.Precise
public import B0009.PrimeSupport
public import B0009.Projection
public import B0009.ProjectionLimits
public import B0009.ProjectionStep
public import B0009.ProofSpace
public import B0009.QuadraticTradeoff
public import B0009.RepeatedGraph
public import B0009.RepeatedTime
public import B0009.RepeatedUpper
public import B0009.Reroute
public import B0009.ResolutionCurve
public import B0009.ResolveProjection
public import B0009.SemanticBatch
public import B0009.SlidingCharge
public import B0009.SpaceProduct
public import B0009.SpaceTransfer
public import B0009.Statements.Basic
public import B0009.Statements.Curve
public import B0009.Substitution
public import B0009.Tradeoff
public import B0009.XorProjection

public section

namespace B0009

theorem R0031 : Statements.ResolutionCurve :=
  Pebbling.Repeated.Bounds.resolution_curve

#print axioms R0031

theorem R0032 : Statements.CumulativeCurve :=
  Pebbling.Repeated.Cost.curve

#print axioms R0032

theorem R0033 : Statements.SimultaneousGain :=
  Pebbling.Repeated.Cost.simultaneous_gain

#print axioms R0033

end B0009
