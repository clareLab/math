module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0016.Statements

abbrev Lit : Type := ℕ × Bool

abbrev Clause : Type := List Lit

abbrev CNF : Type := List Clause

abbrev Word : Type := List Bool

def litVal (a : ℕ → Bool) (l : Lit) : Bool := a l.1 == l.2

def holds (a : ℕ → Bool) (G : CNF) : Bool := G.all (fun c => c.any (litVal a))

def Sat (G : CNF) : Prop := ∃ a : ℕ → Bool, holds a G = true

def ext {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

def bitAt (w : Word) (i : ℕ) : Bool := w.getD i false

def Solution (n : ℕ) (G : CNF) (x : Fin n → Bool) : Prop := holds (ext x) G = true

def UniqueSolution (n : ℕ) (G : CNF) (x : Fin n → Bool) : Prop :=
  Solution n G x ∧ ∀ y : Fin n → Bool, Solution n G y → y = x

def Exact3 (n : ℕ) (G : CNF) : Prop :=
  ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < n

def encNats (l : List ℕ) : Word := l.flatMap (fun k => List.replicate k true ++ [false])

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def serClause (c : Clause) : List ℕ := c.length :: c.flatMap (fun l => [l.1, bitNat l.2])

def serCNF (G : CNF) : List ℕ := G.length :: G.flatMap serClause

def encCNF (G : CNF) : Word := encNats (serCNF G)

structure Approximator where
  coins : Polynomial ℕ
  out : (N : ℕ) → CNF → Word → Fin N → Bool

def coinLen (A : Approximator) (N : ℕ) (G : CNF) : ℕ := A.coins.eval (N + (encCNF G).length)

noncomputable def successProb (A : Approximator) (N : ℕ) (G : CNF) (x : Fin N → Bool) : ℝ :=
  ((Finset.univ.filter (fun c : Fin (coinLen A N G) → Bool =>
    hammingDist (A.out N G (List.ofFn c)) x ≤ N / 2)).card : ℝ) / 2 ^ coinLen A N G

def Approximates (A : Approximator) (β : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (G : CNF) (x : Fin N → Bool), Exact3 N G → N % 2 = 1 → UniqueSolution N G x →
    β N ≤ successProb A N G x

def PolyTimeFun (f : Word → Word) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode f)

end B0016.Statements
