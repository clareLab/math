module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open scoped ComplexConjugate

namespace Selberg

def line (x t : ℝ) : ℂ := x + (t:ℂ)*Complex.I

end Selberg
