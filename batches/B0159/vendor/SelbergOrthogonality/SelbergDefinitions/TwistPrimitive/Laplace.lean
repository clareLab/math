module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology ContDiff FourierTransform

namespace Selberg.Explicit

structure Bump (h : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ h
  supp : HasCompactSupport h

end Selberg.Explicit
