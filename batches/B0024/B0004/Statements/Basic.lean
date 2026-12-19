import Mathlib

namespace B0004.Statements

open Finset

abbrev Lit (V : Type) : Type := V × Bool

abbrev Clause (V : Type) : Type := Finset (Lit V)

abbrev CNF (V : Type) : Type := Finset (Clause V)

section CNF

variable {V : Type} [DecidableEq V]

def CNF.Holds (F : CNF V) (x : V → Bool) : Prop := ∀ c ∈ F, ∃ l ∈ c, x l.1 = l.2

instance CNF.holdsDec (F : CNF V) (x : V → Bool) : Decidable (F.Holds x) :=
  inferInstanceAs (Decidable (∀ c ∈ F, ∃ l ∈ c, x l.1 = l.2))

def CNF.Sat (F : CNF V) : Prop := ∃ x : V → Bool, F.Holds x

def CNF.Exact3 (F : CNF V) : Prop := ∀ c ∈ F, c.card = 3 ∧ (c.image Prod.fst).card = 3

def CNF.vars (F : CNF V) : Finset V := F.biUnion fun c => c.image Prod.fst

def CNF.ext (F : CNF V) (x : F.vars → Bool) (v : V) : Bool :=
  if h : v ∈ F.vars then x ⟨v, h⟩ else false

def CNF.models (F : CNF V) : Finset (F.vars → Bool) :=
  univ.filter fun x => F.Holds (F.ext x)

noncomputable def sgn (b : Bool) : ℝ := if b then -1 else 1

noncomputable def CNF.corr1 (F : CNF V) (i : F.vars) : ℝ :=
  (∑ x ∈ F.models, sgn (x i)) / F.models.card

noncomputable def CNF.corr2 (F : CNF V) (i j : F.vars) : ℝ :=
  (∑ x ∈ F.models, sgn (x i) * sgn (x j)) / F.models.card

noncomputable def CNF.beta (F : CNF V) : ℝ :=
  max (⨆ i, |F.corr1 i|) (⨆ p : {p : F.vars × F.vars // p.1 ≠ p.2}, |F.corr2 p.1.1 p.1.2|)

end CNF

structure SAT3 where
  n : ℕ
  clauses : List (Fin 3 → Fin n × Bool)

def SAT3.Sat (H : SAT3) : Prop :=
  ∃ x : Fin H.n → Bool, ∀ c ∈ H.clauses, ∃ k : Fin 3, x (c k).1 = (c k).2

def HasClique {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin N), G.IsNClique k s

end B0004.Statements
