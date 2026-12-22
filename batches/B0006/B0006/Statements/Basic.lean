module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Pairwise.Basic

@[expose] public section

namespace B0006.Statements

abbrev Literal := Nat × Bool
abbrev Assignment := Nat → Bool
abbrev Term := Finset Literal
abbrev Clause := Finset Literal
abbrev Family := Finset (Finset Term)
abbrev BlockCNF := Finset Clause
abbrev BlockFunction := Nat → Assignment → Bool
abbrev Blocks := Nat → Finset Nat

def Fits (a : Assignment) (t : Term) : Prop := ∀ l ∈ t, a l.1 = l.2

def Holds (a : Assignment) (D : Finset Term) : Prop := ∃ t ∈ D, Fits a t

def Models (D : Family) (a : Assignment) : Prop := ∀ d ∈ D, Holds a d

def Hit (read : BlockFunction) (a : Assignment) (C : Clause) : Prop :=
  ∃ l ∈ C, read l.1 a = l.2

def Implies (D : Family) (read : BlockFunction) (G : BlockCNF) : Prop :=
  ∀ a, Models D a → ∀ C ∈ G, Hit read a C

def Precise (D : Family) (read : BlockFunction) (G : BlockCNF) : Prop :=
  Implies D read G ∧ ∀ C ∈ G, ∀ l ∈ C,
    ¬ Implies D read (insert (C.erase l) (G.erase C))

def opposite (l : Literal) : Literal := (l.1, !l.2)

def ProperClause (C : Clause) : Prop := ∀ l ∈ C, opposite l ∉ C

def blocks (G : BlockCNF) : Finset Nat := G.biUnion fun C => C.image Prod.fst

def parity (S : Finset Nat) (a : Assignment) : Bool :=
  decide ((S.filter fun i => a i).card % 2 = 1)

def xorRead (B : Blocks) : BlockFunction := fun i => parity (B i)

def xorVars (B : Blocks) (G : BlockCNF) : Finset Nat := (blocks G).biUnion B

/-- R0018 Exponent k for precise implication: if m k-DNF formulas precisely imply a CNF over
  disjoint (k+1)-bit XOR blocks whose clauses contain no complementary literals, those blocks
  contain at most (k+1)(1+k+k·2^(k+1))^(k-1)·m^k variables -/
def XorBound : Prop :=
  ∀ (k : Nat) (D : Family) (G : BlockCNF) (B : Blocks), 0 < k →
    (∀ d ∈ D, ∀ t ∈ d, t.card ≤ k) →
    (blocks G : Set Nat).PairwiseDisjoint B →
    (∀ i ∈ blocks G, (B i).card = k + 1) →
    (∀ C ∈ G, ProperClause C) →
    Precise D (xorRead B) G →
    (xorVars B G).card ≤ (k + 1) * (1 + k + k * 2 ^ (k + 1)) ^ (k - 1) * D.card ^ k

end B0006.Statements
