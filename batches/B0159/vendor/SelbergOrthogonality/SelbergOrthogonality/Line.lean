module

public import SelbergDefinitions.Line
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Selberg

@[simp] theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem continuous_line (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop

theorem line_reflect (x t : ℝ) : 1 - conj (line (-x) t) = line (1+x) t := by
  apply Complex.ext <;> simp [sub_eq_add_neg]

end Selberg
