module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import SelbergDefinitions.Factorization.Basic
public import SelbergDefinitions.Reflection.Main
public import SelbergDefinitions.Reflection.TwData

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate

namespace Selberg

def chars0 : Reflection.Chars Unit where
  bar := id
  bar_bar _ := rfl
  val _ _ := 1
  val_norm _ _ := by simp
  val_bar _ _ := by simp
  q _ := 1
  q_ge _ := le_rfl

end Selberg
