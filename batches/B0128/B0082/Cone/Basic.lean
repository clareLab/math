module

public import B0082.Statements.Main
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0082

open scoped NNReal

noncomputable def euclideanConeDist {α : Type*} (δ : α → α → ℝ) (x y : ℝ≥0 × α) : ℝ :=
  Real.sqrt ((x.1 : ℝ) ^ 2 + (y.1 : ℝ) ^ 2 -
    2 * (x.1 : ℝ) * (y.1 : ℝ) * Real.cos (min Real.pi (δ x.2 y.2)))

end B0082
