module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Reflection
public import SelbergDefinitions.TwistPrimitive.Completed
public import SelbergDefinitions.TwistPrimitive.Laplace

@[expose] public section

noncomputable section
open Complex Filter Set Finset MeasureTheory
open scoped Topology

namespace Selberg.Explicit

def cube (ι : Type*) : Set (ι → ℝ) := {y | ∀ i, |y i| ≤ 1}

end Selberg.Explicit
