module

public import B0193.Statements.Main
public import B0193.Algebra.CompactNakayama
public import B0193.Algebra.NormFiltration
public import B0193.Algebra.SupportDimension
public import B0193.Algebra.Parameters
public import B0193.Algebra.LiftRecursion
public import B0193.Algebra.KernelRank
public import B0193.Algebra.UniformNorm
public import B0193.Algebra.CyclotomicOrders
public import B0193.Algebra.CyclotomicSpecialization
public import B0193.Algebra.CyclotomicRank
public import B0193.Algebra.AllOrders
public import B0193.Algebra.PlaneAvoidance
public import B0193.Algebra.CokernelComparison
public import B0193.Algebra.ExteriorSequence
public import B0193.Algebra.ClosedCoinvariants
public import B0193.Algebra.CoinvariantRank
public import B0193.Algebra.DerivedAction
public import B0193.Algebra.FixedKernelRank
public import B0193.Algebra.PadicScalars
public import B0193.Algebra.ProcyclicQuotient
public import B0193.Algebra.NormGrowth
public import B0193.Algebra.ImmediateNormGrowth
public import B0193.Algebra.LatticeAction
public import B0193.Arithmetic.ClassNumberGrowth
public import B0193.Arithmetic.PrimaryNormSurjective
public import B0193.Algebra.UniformSpecialization
public import B0193.Algebra.UniformPlane
public import B0193.Algebra.TraceCriterion
public import B0193.Algebra.LatticeCriterion
public import B0193.Algebra.ContinuousComparison
public import B0193.Algebra.KernelGeneration
public import B0193.Algebra.ConjugationModule
public import B0193.Algebra.SubgroupAbelianization
public import B0193.Algebra.CyclotomicGrowth
public import B0193.Arithmetic.UnramifiedAction
public import B0193.Arithmetic.UnramifiedSurjection
public import B0193.Arithmetic.PrimeConjugacy
public import B0193.Arithmetic.OrdinaryRestrictionKernel
public import B0193.Arithmetic.OrdinaryLayerRelations
public import B0193.Arithmetic.OrdinaryStabilization
public import B0193.Arithmetic.OrdinaryQuotientStabilization
public import B0193.Arithmetic.OrdinaryBaseChange
public import B0193.Arithmetic.OrdinaryTraceStabilization
public import B0193.Arithmetic.AbelianConjugation
public import B0193.Arithmetic.OrdinaryQuotientGrowth
public import B0193.Arithmetic.AxisTraceOrders
public import B0193.Arithmetic.TraceLift
public import B0193.Arithmetic.RectangularTraceOrders
public import B0193.Arithmetic.OrdinaryPrimaryComponent
public import B0193.Arithmetic.OrdinaryEmbeddings
public import B0193.Arithmetic.RationalSinglePrime
public import B0193.Arithmetic.SinglePrimeLayers
public import B0193.Arithmetic.GaussianTowers
public import B0193.Arithmetic.RationalLattices
public import B0193.Arithmetic.EisensteinLattices
public import B0193.Arithmetic.UnramifiedFiniteGeneration
public import B0193.Algebra.CompactImageSpan
public import B0193.Algebra.AbelianKernelImage
public import B0193.Arithmetic.UnramifiedCokernel
public import B0193.Algebra.InertiaIntersectionRank
public import B0193.Arithmetic.RestrictionGenerators
public import B0193.Algebra.CoinvariantNormBound
public import B0193.Algebra.AbelianRelationKernel
public import B0193.Arithmetic.RelativeInertiaImage
public import B0193.Arithmetic.RelativeInertiaAction
public import B0193.Arithmetic.OrdinaryDescentKernel
public import B0193.Arithmetic.RelativeAbelianization
public import B0193.Arithmetic.RelativeInertiaRepresentatives
public import B0193.Arithmetic.RelativeTraceOrders
public import B0193.Arithmetic.RelativeCoinvariants
public import B0193.Arithmetic.CoinvariantTraceOrders
public import B0193.Arithmetic.UnramifiedCyclotomicCriterion
public import B0193.Arithmetic.CyclotomicTraceGrowth
public import B0193.Arithmetic.CyclicCoordinateLift
public import B0193.Arithmetic.CyclicTraceLowerBound
public import B0193.Algebra.CyclotomicKernelStabilization
public import B0193.Algebra.LatticeSpecialization
public import B0193.Arithmetic.UnramifiedSpecialization
public import B0193.Arithmetic.PlaneCoordinates
public import B0193.Arithmetic.SubgroupProjections
public import B0193.Arithmetic.PlaneInertia
public import B0193.Arithmetic.AdjacentTraceCriterion
public import B0193.Algebra.UniformLatticeGrowth
public import B0193.Arithmetic.PlaneRestriction
public import B0193.Algebra.TwoNormImages
public import B0193.Arithmetic.OrdinaryClassGroup
public import B0193.Arithmetic.FiniteLayerClasses
public import B0193.Arithmetic.LatticeInertia
public import B0193.Arithmetic.AxisClassNumbers
public import B0193.Arithmetic.LineRamification
public import B0193.Arithmetic.LineClassCriterion
public import B0193.Arithmetic.UniquePrimeClasses
public import B0193.Arithmetic.CyclicClassGrowth
public import B0193.Arithmetic.OneVariable
public import B0193.Arithmetic.CyclotomicLayerClasses
public import B0193.Arithmetic.AbsoluteFrobenius
public import B0193.Arithmetic.FrobeniusRestriction
public import B0193.Arithmetic.PrimaryFrobenius
public import B0193.Arithmetic.PrimaryPrimeClasses
public import B0193.Arithmetic.ArtinNorm
public import B0193.Arithmetic.ArtinConjugation
public import B0193.Arithmetic.ClassTraceComparison
public import B0193.Arithmetic.IntegralCriterion
public import B0193.Arithmetic.ClassTraceOrders
public import B0193.Arithmetic.ArtinNormSurjectivity
public import B0193.Arithmetic.AxisNormGrowth
public import B0193.Arithmetic.PrimaryNormKernel
public import B0193.Arithmetic.AxisNormKernel
public import B0193.Arithmetic.AxisNormRecurrence
public import B0193.Arithmetic.AxisModule
public import B0193.Arithmetic.AxisSubmodules
public import B0193.Arithmetic.SmallAxisNorm
public import B0193.Arithmetic.PlaneDecompositionIndex
public import B0193.Arithmetic.ElementaryNormGrowth
public import B0193.Arithmetic.UniformClassGrowth
public import B0193.Arithmetic.AxisRankBound
public import B0193.Arithmetic.OrdinaryCoinvariantRank
public import B0193.Arithmetic.LowerClassGrowth
public import B0193.Arithmetic.NumericalCriterion

public import B0193.Arithmetic.SmallNormKernels

public section

namespace B0193

theorem R0522 : Statements.IntegralClassCriterion :=
  ⟨integral_criterion, integral_growth, class_trace_orders, one_variable⟩

theorem R0523 : Statements.ClassNumberCriterion :=
  ⟨numerical_criterion, lower_class_growth, uniform_class_growth⟩

theorem R0524 : Statements.SmallNormKernels :=
  small_norm_kernels

#print axioms R0522
#print axioms R0523
#print axioms R0524

end B0193
