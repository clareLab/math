module

public import B0006.Support

@[expose] public section

namespace B0006
open Finset Statements

theorem clause_iff (C : Clause) (a : Assignment) : Holds a (asDNF C) ↔ Hit raw a C := by
  simp only [Holds, asDNF, exists_mem_image, Fits, mem_singleton, forall_eq, Hit, raw]

namespace Statements.Trace

variable {α : Type} [DecidableEq α] {F D E G : Finset α} {rule : Finset α → α → Prop}
    {ok : Finset α → Prop} {d l a b : Nat}

theorem last (h : Trace F rule ok D E d l) : ok E := by
  cases h <;> assumption

theorem downloads_le (h : Trace F rule ok D E d l) : d ≤ l := by
  induction h with
  | idle => exact Nat.le_refl _
  | next _ step _ ih => cases step <;> omega

theorem append (h : Trace F rule ok D E d l) (g : Trace F rule ok E G a b) :
    Trace F rule ok D G (d+a) (l+b) := by
  induction g with
  | idle => exact h
  | next _ step space ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact .next ih step space

end Statements.Trace

end B0006
