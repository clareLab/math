module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Log
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped PowerSeries

namespace Selberg.Prescription

def linearFactors (α : List ℂ) : ℂ[X] :=
  (α.map fun a => 1 - C a * X).prod

end Selberg.Prescription
