module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal

namespace Selberg

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def unitCube (κ : Type*) : Set (κ → ℝ) := Set.pi univ fun _ => Icc (-1) 1

end Selberg
