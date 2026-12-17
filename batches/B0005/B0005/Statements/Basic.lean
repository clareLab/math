module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace B0005.Statements

abbrev Literal := ℕ × Bool

abbrev Assignment := ℕ → Bool

abbrev Term := Finset Literal

def opposite (l : Literal) : Literal := (l.1, !l.2)

def Fits (a : Assignment) (t : Term) : Prop := ∀ l ∈ t, a l.1 = l.2

def Holds (a : Assignment) (d : Finset Term) : Prop := ∃ t ∈ d, Fits a t

def MinimallyUnsatisfiable (D : Finset (Finset Term)) : Prop :=
  (¬ ∃ a, ∀ d ∈ D, Holds a d) ∧
    ∀ d ∈ D, ∀ t ∈ d, ∀ u, u ⊂ t →
      ∃ a, ∀ v ∈ insert (insert u (d.erase t)) (D.erase d), Holds a v

def varSet (D : Finset (Finset Term)) : Finset ℕ :=
  D.biUnion fun d => d.biUnion fun t => t.image Prod.fst

/-- R0017 Nordström–Razborov conjecture: every minimally unsatisfiable set of m k-DNF formulas
  with no complementary literals in a term, minimal in that replacing one term of one formula
  by any proper subterm makes the set satisfiable, has at most (km)^k variables -/
def NordstromRazborov : Prop :=
  ∀ (k : ℕ) (D : Finset (Finset Term)), 0 < k →
    (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
    (∀ d ∈ D, ∀ t ∈ d, ∀ l ∈ t, opposite l ∉ t) →
    MinimallyUnsatisfiable D → (varSet D).card ≤ (k * D.card) ^ k

def ExplicitBound : Prop :=
  ∀ (k : ℕ) (D : Finset (Finset Term)), 0 < k →
    (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
    (∀ d ∈ D, ∀ t ∈ d, ∀ l ∈ t, opposite l ∉ t) →
    MinimallyUnsatisfiable D →
      (varSet D).card ≤ k * D.card * (k * (D.card - 1) + 1) ^ (k - 1)

end B0005.Statements
