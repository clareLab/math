module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import SelbergDefinitions.Interpolation.Kappa
public import SelbergDefinitions.Interpolation.SignShort
public import SelbergDefinitions.Recovery.KernelBase

@[expose] public section

noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology

namespace Selberg.Interpolation

def secK (g : ℝ → ℂ) (X H y x m : ℝ) : ℂ :=
  g (m * y * x) - g (m * y * X) - ((x - X) / H : ℝ) • (g (m * y * (X + H)) - g (m * y * X))

def delK (g : ℝ → ℂ) (Bs y m : ℝ) : ℂ :=
  (∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * g (y * (m + Bs * z))) - g (y * m)

def taylorK (g : ℝ → ℂ) (X y x m : ℝ) : ℂ :=
  g (m * y * x) - g (m * y * X) - (x - X) • deriv (fun z => g (m * y * z)) X

end Selberg.Interpolation
