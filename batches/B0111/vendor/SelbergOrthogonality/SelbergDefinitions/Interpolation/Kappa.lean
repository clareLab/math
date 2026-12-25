module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Selberg.Interpolation

def kapBump : ContDiffBump (0 : ℝ) := ⟨1 / 9, 1 / 8, by norm_num, by norm_num⟩

def kapDensity : ℝ → ℝ := kapBump.normed volume

def kap (z : ℝ) : ℝ :=
  (3 / 2) * kapDensity (z - 1 / 4) - (1 / 2) * kapDensity (z - 3 / 4)

end Selberg.Interpolation
