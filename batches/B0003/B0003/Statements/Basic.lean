import Mathlib

namespace B0003.Statements

abbrev Lit : Type := ℕ × Bool

abbrev Clause : Type := List Lit

abbrev CNF : Type := List Clause

def litVal (a : ℕ → Bool) (l : Lit) : Bool := a l.1 == l.2

def holds (a : ℕ → Bool) (G : CNF) : Bool := G.all (fun c => c.any (litVal a))

def ext {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

def Solution (n : ℕ) (G : CNF) (x : Fin n → Bool) : Prop := holds (ext x) G = true

def UniqueSolution (n : ℕ) (G : CNF) (x : Fin n → Bool) : Prop :=
  Solution n G x ∧ ∀ y : Fin n → Bool, Solution n G y → y = x

def Exact3 (n : ℕ) (G : CNF) : Prop :=
  ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < n

def pre {n : ℕ} (p x : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => pre p x i ^^ (ext p i && ext x i)

def dot {n : ℕ} (p x : Fin n → Bool) : Bool := pre p x n

end B0003.Statements
