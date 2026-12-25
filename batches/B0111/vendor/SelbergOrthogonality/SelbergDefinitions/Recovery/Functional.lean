module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SelbergDefinitions.Recovery.KernelBase
public import SelbergDefinitions.Recovery.MainTermStrip

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def recW (d L e : ℕ) (ς : ℝ) (x : ℝ) : ℝ :=
  mainW (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e) (tau d) ς x

def recVnorm (d L e : ℕ) (ς : ℝ) : ℝ :=
  1 + sSup ((fun u : ℝ => u ^ tau d * |recW d L e ς u|) '' Ioi 0)

def recV (d L e : ℕ) (ς : ℝ) (x : ℝ) : ℝ := recW d L e ς x / recVnorm d L e ς

def recFunctional (d L e : ℕ) (ς : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in Ioi 0, (recV d L e ς x : ℂ) * f x).re

end Selberg
