module

public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace B0001.Statements.Logic

abbrev Var : Type := ℕ

abbrev Lit : Type := Var × Bool

abbrev Clause : Type := List Lit

abbrev CNF : Type := List Clause

def litHolds (a : Var → Bool) (l : Lit) : Prop := a l.1 = l.2

def clauseHolds (a : Var → Bool) (c : Clause) : Prop := ∃ l ∈ c, litHolds a l

def cnfHolds (a : Var → Bool) (φ : CNF) : Prop := ∀ c ∈ φ, clauseHolds a c

def Sat (φ : CNF) : Prop := ∃ a : Var → Bool, cnfHolds a φ

end B0001.Statements.Logic
