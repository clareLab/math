module

public import B0009.PrimeSupport

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def idSubst : SubstFn := fun i a => a i

theorem clause_iff (C : Clause) (a : Assignment) : Holds a (asDNF C) ↔ Sat idSubst a C := by
  simp only [Holds, asDNF, exists_mem_image, Fits, mem_singleton, forall_eq, Sat, idSubst]

variable {α : Type} [DecidableEq α]

section

variable {F D E G : Finset α} {rule : Finset α → α → Prop}
    {ok : Finset α → Prop} {d l a b : Nat}

theorem _root_.B0009.Statements.Trace.last (h : Trace F rule ok D E d l) : ok E := by
  cases h <;> assumption

theorem _root_.B0009.Statements.Trace.downloads_le (h : Trace F rule ok D E d l) : d ≤ l := by
  induction h with
  | idle => exact Nat.le_refl _
  | next _ step _ ih => cases step <;> omega

theorem _root_.B0009.Statements.Trace.append (h : Trace F rule ok D E d l)
    (g : Trace F rule ok E G a b) :
    Trace F rule ok D G (d+a) (l+b) := by
  induction g with
  | idle => exact h
  | next _ step space ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact .next ih step space

end

inductive Resolve (G : BlockCNF) : Clause → Prop
  | pivot {A B : Clause} {l : Literal} (left : A ∈ G) (right : B ∈ G)
      (pos : l ∈ A) (neg : opposite l ∈ B)
      (clean : ProperClause (A.erase l ∪ B.erase (opposite l))) :
      Resolve G (A.erase l ∪ B.erase (opposite l))

abbrev Derive (F : BlockCNF) (space : Nat) :=
  Trace F Resolve (fun G => (blocks G).card ≤ space)

def Refutation (F : BlockCNF) (space d l : Nat) : Prop :=
  ∃ G, Derive F space ∅ G d l ∧ ∅ ∈ G

end B0009.Resolution
