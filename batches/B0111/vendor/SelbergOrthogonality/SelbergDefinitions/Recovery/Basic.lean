module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import SelbergDefinitions.Line
public import SelbergDefinitions.Prescription.Local
public import SelbergDefinitions.TwistGammaFactor

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

def testNorm (σ : ℝ) (f : ℝ → ℂ) : ℝ := ∫ x in Ioi 0, ‖f x‖ * x ^ (-σ)

def gammaQuot (d L e : ℕ) (s : ℂ) : ℂ := twistGamma d L e s / twistGamma d L e (1 - s)

def recKernel (d L e : ℕ) (v : ℝ) : ℝ := (mellinInv constructionVarpi (gammaQuot d L e) v).re

def recR (d L e : ℕ) (w : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  w * ∫ y in Ioi 0, (recKernel d L e (x * y) : ℂ) * conj (f y)

end Selberg
