module

public import B0013.Statements.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace B0013
open Statements Finset

abbrev Word := List Bool

def Completes (f : CNF) (V : Finset ℕ) (a : Assignment) : Prop :=
  ∃ b : Assignment, (∀ i, i ∉ V → a i = b i) ∧ eval f b = true

def radius (k d : ℕ) : ℕ := ∑ j ∈ range d, (d - j) * k.choose j

def AgreeOff (E : ℕ → Prop) (a b : Assignment) : Prop :=
  ∀ i, ¬ E i → a i = b i

def exist : List Block → Finset ℕ
  | [] => ∅
  | p :: ps => p.2 ∪ exist ps

end B0013
