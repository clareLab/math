module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace B0015.Statements

abbrev Lit : Type := ℕ × Bool

abbrev Clause : Type := List Lit

abbrev CNF : Type := List Clause

abbrev Word : Type := List Bool

def litVal (a : ℕ → Bool) (l : Lit) : Bool := a l.1 == l.2

def holds (a : ℕ → Bool) (G : CNF) : Bool := G.all (fun c => c.any (litVal a))

def Sat (G : CNF) : Prop := ∃ a : ℕ → Bool, holds a G = true

def ext {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

def wordBit (w : Word) (i : ℕ) : Bool := w.getD i false

def Solution (n : ℕ) (G : CNF) (x : Fin n → Bool) : Prop := holds (ext x) G = true

def Exact3 (n : ℕ) (G : CNF) : Prop :=
  ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ ∀ l ∈ c, l.1 < n

def encNats (l : List ℕ) : Word := l.flatMap (fun k => List.replicate k true ++ [false])

def bitNat (b : Bool) : ℕ := if b then 1 else 0

def serBits (w : Word) : List ℕ := w.length :: w.map bitNat

def serClause (c : Clause) : List ℕ := c.length :: c.flatMap (fun l => [l.1, bitNat l.2])

def serCNF (G : CNF) : List ℕ := G.length :: G.flatMap serClause

def encCNF (G : CNF) : Word := encNats (serCNF G)

def serWords (ys : List Word) : List ℕ := ys.length :: ys.flatMap serBits

def PolyTimeFun (f : Word → Word) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode f)

def vars (G : CNF) : Finset ℕ := (G.flatten.map Prod.fst).toFinset

def varCount (G : CNF) : ℕ := (G.flatMap fun c => c.map fun l => l.1 + 1).foldl max 0

def HalfRadius (guess : CNF → ℕ → Bool) : Prop :=
  ∀ (N : ℕ) (G : CNF), Exact3 N G → vars G = Finset.range N → Sat G →
    ∃ x : Fin N → Bool, Solution N G x ∧ hammingDist (fun i : Fin N => guess G i) x ≤ N / 2

def reply (guess : CNF → ℕ → Bool) (q : CNF) : Word := (List.range (varCount q)).map (guess q)

structure Adaptive where
  calls : Polynomial ℕ
  next : CNF → List Word → Option CNF
  out : CNF → List Word → Option Word

def serOption {α : Type} (s : α → List ℕ) : Option α → List ℕ
  | none => [0]
  | some a => 1 :: s a

def Adaptive.Poly (M : Adaptive) : Prop :=
  (∃ F : Word → Word, PolyTimeFun F ∧
    ∀ G ys, F (encNats (serCNF G ++ serWords ys)) = encNats (serOption serCNF (M.next G ys))) ∧
  (∃ F : Word → Word, PolyTimeFun F ∧
    ∀ G ys, F (encNats (serCNF G ++ serWords ys)) = encNats (serOption serBits (M.out G ys)))

def Adaptive.replies (M : Adaptive) (guess : CNF → ℕ → Bool) (G : CNF) : ℕ → List Word
  | 0 => []
  | k + 1 =>
    let ys := M.replies guess G k
    (M.next G ys).elim ys (fun q => ys ++ [reply guess q])

def Adaptive.transcript (M : Adaptive) (guess : CNF → ℕ → Bool) (G : CNF) : List Word :=
  M.replies guess G (M.calls.eval (encCNF G).length)

/-- R0047 Half-radius search for 3-SAT: there are a polynomial p and an adaptive oracle algorithm
  whose next query and output, each possibly absent, are computed in polynomial time by Mathlib
  multi-stack Turing machines from the unary encoding of the formula and the answers so far, such
  that for every oracle that answers each CNF query with one bit for each index from 0 to its
  largest variable index and answers every satisfiable exact-3 CNF (three distinct variables in each
  clause) on exactly the variables 0, ..., N - 1 within Hamming distance ⌊N/2⌋ of a satisfying
  assignment, and every exact-3 CNF G whose unary encoding has length L, the algorithm stops after
  at most p(L) queries, every answer has at most p(L) bits, and it outputs a satisfying assignment
  of G, as bits for variables 0, 1, ... with missing bits false, if G is satisfiable and nothing
  otherwise -/
def HalfRadiusSearch : Prop :=
  ∃ M : Adaptive, M.Poly ∧
    ∀ guess : CNF → ℕ → Bool, HalfRadius guess → ∀ G : CNF, (∃ n, Exact3 n G) →
      M.next G (M.transcript guess G) = none ∧
        (∀ y ∈ M.transcript guess G, y.length ≤ M.calls.eval (encCNF G).length) ∧
        (Sat G → ∃ w, M.out G (M.transcript guess G) = some w ∧ holds (wordBit w) G = true) ∧
        (¬ Sat G → M.out G (M.transcript guess G) = none)

end B0015.Statements
