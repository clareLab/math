module

public import B0009.Statements.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

open B0009.Statements

namespace B0009
open Finset

def Consistent (t : Term) : Prop := ∃ a : Assignment, Fits a t

theorem consistent_iff_no_opposite (t : Term) :
    Consistent t ↔ ∀ l ∈ t, opposite l ∉ t := by
  constructor
  · rintro ⟨a, fits⟩ l hl anti
    have h : a l.1 = !l.2 := fits _ anti
    rw [fits _ hl] at h
    cases l.2 <;> simp_all
  · intro clean
    refine ⟨fun i => decide ((i, true) ∈ t), ?_⟩
    rintro ⟨i, b⟩ lit
    cases b
    · exact decide_eq_false (clean _ lit)
    · exact decide_eq_true lit

end B0009
