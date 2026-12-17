module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace B0009.Statements

abbrev Literal := Nat × Bool
abbrev Assignment := Nat → Bool
abbrev Term := Finset Literal
abbrev Clause := Finset Literal
abbrev Formula := Finset Term
abbrev Family := Finset (Finset Term)
abbrev BlockCNF := Finset (Finset Literal)

def Fits (a : Assignment) (t : Term) : Prop := ∀ l ∈ t, a l.1 = l.2

def Holds (a : Assignment) (D : Finset Term) : Prop := ∃ t ∈ D, Fits a t

def Models (D : Family) (a : Assignment) : Prop := ∀ d ∈ D, Holds a d

def opposite (l : Literal) : Literal := (l.1, !l.2)

def ProperClause (C : Finset Literal) : Prop := ∀ l ∈ C, opposite l ∉ C

def asDNF (C : Clause) : Formula := C.image fun l => {l}

inductive Move {α : Type} [DecidableEq α] (axioms : Finset α) (rule : Finset α → α → Prop) :
    Finset α → Finset α → Nat → Nat → Prop
  | load {D A} (source : A ∈ axioms) : Move axioms rule D (insert A D) 1 1
  | infer {D A} (reason : rule D A) : Move axioms rule D (insert A D) 0 1
  | drop {D A} (present : A ∈ D) : Move axioms rule D (D.erase A) 0 0

inductive Trace {α : Type} [DecidableEq α] (axioms : Finset α) (rule : Finset α → α → Prop)
    (ok : Finset α → Prop) : Finset α → Finset α → Nat → Nat → Prop
  | idle {D} (space : ok D) : Trace axioms rule ok D D 0 0
  | next {D E G d l a b} (before : Trace axioms rule ok D E d l)
      (step : Move axioms rule E G a b) (space : ok G) :
      Trace axioms rule ok D G (d+a) (l+b)

def Semantic (D : Family) (d : Formula) : Prop := ∀ a, Models D a → Holds a d

inductive Syntax (D : Family) : Formula → Prop
  | cut {T : Term} {B C : Formula} (left : insert T B ∈ D)
      (right : asDNF (T.image opposite) ∪ C ∈ D) : Syntax D (B ∪ C)
  | introAnd {A : Formula} {T U : Term} (left : insert T A ∈ D) (right : insert U A ∈ D) :
      Syntax D (insert (T ∪ U) A)
  | elimAnd {A : Formula} {T U : Term} (src : insert T A ∈ D) (sub : U ⊆ T) :
      Syntax D (insert U A)
  | weaken {A B : Formula} (src : A ∈ D) (sub : A ⊆ B) : Syntax D B

def Within (k s : Nat) (D : Family) : Prop :=
  D.card ≤ s ∧ ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k

abbrev Source (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) :=
  Trace (Q.image asDNF) rule (Within k s)

def Refutes (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) (d l : Nat) : Prop :=
  ∃ D, Source Q k s rule ∅ D d l ∧ ∅ ∈ D

inductive Volume (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) :
    Family → Nat → Nat → Nat → Prop
  | start : Volume Q k s rule ∅ 0 0 0
  | next {D E d l z a b} (prev : Volume Q k s rule D d l z)
      (act : Move (Q.image asDNF) rule D E a b) (ok : Within k s E) :
      Volume Q k s rule E (d+a) (l+b) (z+E.card)

def Cumulative (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop)
    (d l z : Nat) : Prop := ∃ D, Volume Q k s rule D d l z ∧ ∅ ∈ D

end B0009.Statements
