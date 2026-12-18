module

public import B0016.Statements.Basic

@[expose] public section

namespace B0016.Statements

inductive Instr : Type where
  | coin : Instr
  | const : Bool → Instr
  | nand : ℕ → ℕ → Instr
  | ask : ℕ → List (Clause × ℕ) → ℕ → Instr

structure Sampler where
  instrs : List Instr
  out : List ℕ

def query (w : Word) (body : List (Clause × ℕ)) : CNF :=
  (body.filter (fun e => bitAt w e.2)).map Prod.fst

def coinWord (A : Approximator) (N : ℕ) (G : CNF) (w : Word) (r : ℕ) : Word :=
  List.ofFn (fun i : Fin (coinLen A N G) => bitAt w (r + i))

noncomputable def expect (A : Approximator) : List Instr → Word → (Word → ℝ) → ℝ
  | [], w, f => f w
  | .coin :: gs, w, f => (expect A gs (w ++ [false]) f + expect A gs (w ++ [true]) f) / 2
  | .const b :: gs, w, f => expect A gs (w ++ [b]) f
  | .nand i j :: gs, w, f => expect A gs (w ++ [!(bitAt w i && bitAt w j)]) f
  | .ask N body r :: gs, w, f =>
    expect A gs (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) f

noncomputable def prob (A : Approximator) (C : Sampler) (y : Word) : ℝ :=
  expect A C.instrs [] (fun w => if C.out.map (bitAt w) = y then 1 else 0)

def words (m : ℕ) : Finset Word := Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)

noncomputable def tv (A : Approximator) (C D : Sampler) : ℝ :=
  (∑ y ∈ words C.out.length ∪ words D.out.length, |prob A C y - prob A D y|) / 2

def serInstr : Instr → List ℕ
  | .coin => [0]
  | .const b => [1, bitNat b]
  | .nand i j => [2, i, j]
  | .ask N body r => [3, N, body.length] ++ body.flatMap (fun e => serClause e.1 ++ [e.2]) ++ [r]

def serSampler (C : Sampler) : List ℕ :=
  (C.instrs.length :: C.instrs.flatMap serInstr) ++ (C.out.length :: C.out)

def encPair (C D : Sampler) : Word := encNats (serSampler C ++ serSampler D)

/-- R0048 Square-root advantage at half radius reduces SAT to statistical difference: for every
  c > √(ln 2), every N₀ and every polynomial p there is a map from CNFs G to pairs of
  samplers, computed on unary encodings in polynomial time by a Mathlib TM2 machine with
  output length polynomial in the length |G| of the encoding of G, such that for every
  approximator (any function, not necessarily computable) that draws p(N+|H|) fair coins on a
  formula H on N variables and, on every exact-3 CNF H with an odd number N ≥ N₀ of variables
  (three distinct variables below N in each clause) and a unique satisfying assignment x,
  outputs a word within Hamming distance ⌊N/2⌋ of x with probability at least 1/2 + c/√N, the
  output distributions of the two samplers are at total variation distance at least 97/100 if
  G is satisfiable and at most 3/100 if not; a sampler is a straight-line program that,
  starting from the empty string, appends fair coins, constants, NANDs of two of its bits and
  the N output bits of the approximator run on the listed clauses whose selector bits are set,
  with its coins read from consecutive bits from a given position, and outputs its bits at
  listed positions, every read past the end giving 0 -/
def SqrtAdvantageToSD : Prop :=
  ∀ (c : ℝ) (N₀ : ℕ), Real.sqrt (Real.log 2) < c → ∀ p : Polynomial ℕ,
    ∃ R : CNF → Sampler × Sampler,
      (∃ F : Word → Word, PolyTimeFun F ∧ ∀ G, F (encCNF G) = encPair (R G).1 (R G).2) ∧
      (∃ q : Polynomial ℕ, ∀ G, (encPair (R G).1 (R G).2).length ≤ q.eval (encCNF G).length) ∧
      ∀ A : Approximator, A.coins = p →
        Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / Real.sqrt N) → ∀ G : CNF,
          (Sat G → 97 / 100 ≤ tv A (R G).1 (R G).2) ∧
          (¬ Sat G → tv A (R G).1 (R G).2 ≤ 3 / 100)

end B0016.Statements
