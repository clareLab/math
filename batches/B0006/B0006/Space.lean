module

public import B0006.Support

@[expose] public section

namespace B0006
open Finset Statements

theorem clause_iff (C : Clause) (a : Assignment) : Holds a (asDNF C) ↔ Hit idFunction a C := by
  simp only [Holds, asDNF, exists_mem_image, Fits, mem_singleton, forall_eq, Hit, idFunction]

namespace Statements.Derivation

variable {α : Type} [DecidableEq α] {F D E G : Finset α} {rule : Finset α → α → Prop}
    {ok : Finset α → Prop} {d l a b : Nat}

theorem last (h : Derivation F rule ok D E d l) : ok E := by
  cases h <;> assumption

theorem downloads_le (h : Derivation F rule ok D E d l) : d ≤ l := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ step _ ih => cases step <;> omega

theorem append (h : Derivation F rule ok D E d l) (g : Derivation F rule ok E G a b) :
    Derivation F rule ok D G (d+a) (l+b) := by
  induction g with
  | refl => exact h
  | tail _ step space ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact .tail ih step space

end Statements.Derivation

end B0006
