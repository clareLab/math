import Mathlib

namespace B0002.Statements

abbrev Var : Type := ℕ

abbrev Lit : Type := Var × Bool

abbrev Clause : Type := List Lit

abbrev CNF : Type := List Clause

def litHolds (a : Var → Bool) (l : Lit) : Prop := a l.1 = l.2

def clauseHolds (a : Var → Bool) (c : Clause) : Prop := ∃ l ∈ c, litHolds a l

def cnfHolds (a : Var → Bool) (φ : CNF) : Prop := ∀ c ∈ φ, clauseHolds a c

def Sat (φ : CNF) : Prop := ∃ a : Var → Bool, cnfHolds a φ

def negLit (l : Lit) : Lit := (l.1, !l.2)

def freshC (z : Var) (c : Clause) : Prop := ∀ l ∈ c, l.1 ≠ z

def Fresh (z : Var) (φ : CNF) : Prop := ∀ c ∈ φ, freshC z c

def tseitin (z : Var) (l₁ l₂ : Lit) : CNF :=
  [[(z, false), l₁], [(z, false), l₂], [negLit l₁, negLit l₂, (z, true)]]

def extend (φ : CNF) (z : Var) (l₁ l₂ : Lit) : CNF := φ ++ tseitin z l₁ l₂

def resolve (c₁ c₂ : Clause) (x : Var) : Clause :=
  c₁.filter (· != (x, true)) ++ c₂.filter (· != (x, false))

inductive Derivable (φ : CNF) : Clause → Prop
  | base {c : Clause} : c ∈ φ → Derivable φ c
  | res {c₁ c₂ : Clause} {x : Var} :
      Derivable φ c₁ → Derivable φ c₂ → (x, true) ∈ c₁ → (x, false) ∈ c₂ →
      Derivable φ (resolve c₁ c₂ x)

def extendAll (φ : CNF) : List (Var × Lit × Lit) → CNF
  | [] => φ
  | t :: ts => extend (extendAll φ ts) t.1 t.2.1 t.2.2

def ExtendEquisat : Prop :=
  ∀ (φ : CNF) (z : Var) (l₁ l₂ : Lit), Fresh z φ → l₁.1 ≠ z → l₂.1 ≠ z →
    (Sat (extend φ z l₁ l₂) ↔ Sat φ)

def ResolutionSound : Prop :=
  ∀ φ : CNF, Derivable φ [] → ¬ Sat φ

def ExtendRefutes : Prop :=
  ∀ (φ : CNF) (z : Var) (l₁ l₂ : Lit), Fresh z φ → l₁.1 ≠ z → l₂.1 ≠ z →
    Derivable (extend φ z l₁ l₂) [] → ¬ Sat φ

end B0002.Statements
