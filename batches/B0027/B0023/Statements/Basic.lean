module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace B0023.Statements

abbrev Sample (I Z : Type) := I → Finset Z

def Agrees {I Z H : Type} (test : Z → H → Prop) (s : Sample I Z) (h : I → H) : Prop :=
  ∀ i, ∀ z ∈ s i, test z (h i)

def point {X : Type} [DecidableEq X] (z : X × Bool) (x : X) : Prop :=
  decide (z.1 = x) = z.2

structure Compression {Z H : Type} (I : Type) [Fintype I] (test : Z → H → Prop) (k : ℕ) where
  keep : Sample I Z → Sample I Z
  out : Sample I Z → I → H
  subset : ∀ s, (∃ h, Agrees test s h) → ∀ i, keep s i ⊆ s i
  correct : ∀ s, (∃ h, Agrees test s h) → Agrees test s (out s)
  stays : ∀ s t, (∃ h, Agrees test s h) → (∀ i, keep s i ⊆ t i) → (∀ i, t i ⊆ s i) →
    out s = out t
  bound : ∀ s, (∃ h, Agrees test s h) → ∑ i, (keep s i).card ≤ k

end B0023.Statements
