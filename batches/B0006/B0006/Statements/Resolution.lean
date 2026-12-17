module

public import B0006.Statements.Basic

@[expose] public section

namespace B0006.Statements

abbrev Formula := Finset Term

def asDNF (C : Clause) : Formula := C.image fun l => {l}

def raw : Readout := fun i a => a i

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
      Trace axioms rule ok D G (d + a) (l + b)

def Semantic (D : Family) (d : Formula) : Prop := ∀ a, Models D a → Holds a d

def Within (k s : Nat) (D : Family) : Prop :=
  D.card ≤ s ∧ ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k

abbrev Source (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) :=
  Trace (Q.image asDNF) rule (Within k s)

def Refutes (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) (d l : Nat) : Prop :=
  ∃ D, Source Q k s rule ∅ D d l ∧ ∅ ∈ D

inductive Resolve (G : BlockCNF) : Clause → Prop
  | pivot {A B : Clause} {l : Literal} (left : A ∈ G) (right : B ∈ G)
      (pos : l ∈ A) (neg : opposite l ∈ B)
      (clean : ProperClause (A.erase l ∪ B.erase (opposite l))) :
      Resolve G (A.erase l ∪ B.erase (opposite l))

abbrev Derive (F : BlockCNF) (space : Nat) :=
  Trace F Resolve (fun G => (blocks G).card ≤ space)

def Refutation (F : BlockCNF) (space d l : Nat) : Prop :=
  ∃ G, Derive F space ∅ G d l ∧ ∅ ∈ G

structure NonAuthoritarian (k : Nat) (J : Finset Nat) (B : Blocks) (read : Readout) : Prop where
  locality : ∀ i ∈ J, ∀ a c, (∀ v ∈ B i, a v = c v) → read i a = read i c
  free : ∀ i ∈ J, ∀ (y : Bool) (V : Finset Nat), V ⊆ B i → V.card ≤ k →
    ∀ a : Assignment, ∃ c : Assignment, read i c = y ∧ ∀ v ∈ V, c v = a v

def Substitution (F : BlockCNF) (read : Readout) (expand : Clause → BlockCNF) : Prop :=
  ∀ C ∈ F, ∀ a, Hit read a C ↔ ∀ U ∈ expand C, Hit raw a U

/-- R0019 Space transfer from semantic k-DNF resolution to resolution: if a CNF with clauses of
  width at most c is substituted through k-non-authoritarian functions on disjoint blocks of
  at most r bits, a semantic R(k) refutation of the substituted formula in formula space s
  with d axiom downloads yields a resolution refutation of the original formula in variable
  space at most 2b, with at most d downloads and length at most d(1+3^b·c), where b =
  (1+k+k·2^r)^(k-1)·s^k -/
def ResolutionTransfer : Prop :=
  ∀ (k r s c d l : Nat) (F : BlockCNF) (B : Blocks) (read : Readout)
    (expand : Clause → BlockCNF), 0 < k → 0 < r →
    (∀ A ∈ F, A.card ≤ c) →
    (blocks F : Set Nat).PairwiseDisjoint B →
    (∀ i ∈ blocks F, (B i).card ≤ r) →
    NonAuthoritarian k (blocks F) B read →
    Substitution F read expand →
    Refutes (F.biUnion expand) k s Semantic d l →
    let b := (1 + k + k * 2 ^ r) ^ (k - 1) * s ^ k
    ∃ u v, Refutation F (2 * b) u v ∧ u ≤ d ∧ v ≤ d * (1 + 3 ^ b * c)

end B0006.Statements
