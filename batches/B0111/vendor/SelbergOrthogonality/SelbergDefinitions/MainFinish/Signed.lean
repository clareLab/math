module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Recovery.Functional
public import SelbergDefinitions.Reflection

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace Selberg.MainFinish

def oscBump : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def oscPsi : ℝ → ℝ := oscBump

end Selberg.MainFinish
