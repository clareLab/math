module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import SelbergDefinitions.Artin.Eisenstein

@[expose] public section

noncomputable section
open NumberField
open scoped Classical

namespace Selberg.Artin

def lam : O := η - 1

def U (a : O) : O := if h : (9 : O) ∣ a ^ 6 - 1 then h.choose else 0

def T (a : O) : ZMod 3 := (cy (U a) : ZMod 3)

def ψ (a : O) : ℂ := if lam ∣ a then 0 else ZMod.stdAddChar (-T a)

end Selberg.Artin
