module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import SelbergDefinitions.Growth
public import SelbergDefinitions.Reflection
public import SelbergDefinitions.TwistCompletion

@[expose] public section

noncomputable section
open Finset Real Set MeasureTheory
open scoped Classical ComplexConjugate

namespace Selberg

def twistFinitePart (A : Archimedean) (C : ℝ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (C:ℂ)⁻¹ * F s * A.reciprocal s

end Selberg
