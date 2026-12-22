module

public import B0005.Statements.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0005

open Statements

variable {ι : Type} [Fintype ι]

def vars (F : ι → Finset Term) : Finset Nat :=
  Finset.univ.biUnion fun i => (F i).biUnion fun t => t.image Prod.fst

structure Minimal (F : ι → Finset Term) : Prop where
  consistent : ∀ i, ∀ t ∈ F i, ∃ a, Fits a t
  unsat : ¬ ∃ a, ∀ i, Holds a (F i)
  erase_satisfiable : ∀ i, ∀ t ∈ F i, ∀ l ∈ t, ∃ a,
    Fits a (t.erase l) ∧ ∀ j, j ≠ i → Holds a (F j)

end B0005
