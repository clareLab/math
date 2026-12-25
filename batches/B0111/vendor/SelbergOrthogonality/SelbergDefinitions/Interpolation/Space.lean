module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity
public import SelbergDefinitions.Recovery.Basic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal ENNReal

namespace Selberg.Interpolation

def wt (a b x : ℝ) : ℝ := x ^ (-a) + x ^ (-b)

def wtN (a b x : ℝ) : ℝ≥0 := Real.toNNReal (wt a b x)

def spM (a b : ℝ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun x => (wtN a b x : ℝ≥0∞))

abbrev Sp (a b : ℝ) := Lp ℂ 1 (spM a b)

end Selberg.Interpolation
