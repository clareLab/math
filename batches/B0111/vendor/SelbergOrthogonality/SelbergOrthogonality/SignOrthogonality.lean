module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Selberg

variable {P : Type*} [Fintype P] [DecidableEq P]

def signValue (b : Bool) : ℝ := if b then 1 else -1

end Selberg
