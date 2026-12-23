module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import SelbergDefinitions.Automorphic.Arch.Lie

@[expose] public section

noncomputable section
open Finset Matrix

namespace Selberg.Automorphic.Arch
variable {n : ℕ}

def rTr (h : GL (Fin n) ℝ) (V : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ := fun g => V (g * h)

end Selberg.Automorphic.Arch
