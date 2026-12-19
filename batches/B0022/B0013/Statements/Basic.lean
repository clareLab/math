module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.TuringMachine.PostTuringMachine

@[expose] public section

namespace B0013.Statements

open Finset

abbrev Literal := ℕ × Bool

abbrev CNF := List (List Literal)

abbrev Assignment := ℕ → Bool

def eval (f : CNF) (a : Assignment) : Bool :=
  f.all fun c => c.any fun l => a l.1 == l.2

def Width (f : CNF) (d : ℕ) : Prop := ∀ c ∈ f, c.length ≤ d

def Holds (c : List Literal) (a : Assignment) : Prop :=
  (c.any fun l => a l.1 == l.2) = true

abbrev ClauseSet := Finset (List Literal)

abbrev Block := Finset ℕ × Finset ℕ

def put (a : Assignment) (S : Finset ℕ) (v : Assignment) : Assignment :=
  fun i => if i ∈ S then v i else a i

def step (a : Assignment) (p : Block) (y x : Assignment) : Assignment :=
  put (put a p.1 y) p.2 x

def scope : List Block → Finset ℕ
  | [] => ∅
  | p :: ps => p.1 ∪ (p.2 ∪ scope ps)

def vars (K : ClauseSet) : Finset ℕ :=
  K.biUnion fun c => (c.map Prod.fst).toFinset

def Miss (K : ClauseSet) (a : Assignment) : Prop :=
  ∃ c ∈ K, ¬ Holds c a

def Lose (K : ClauseSet) : List Block → Assignment → Prop
  | [], a => Miss K a
  | p :: ps, a => ∃ y, ∀ x, Lose K ps (step a p y x)

def remaining (X : Finset ℕ) (q : Block) : Finset ℕ :=
  X ∪ scope [q]

def Fails (X : Finset ℕ) (q : Block) (K : ClauseSet) (a : Assignment) : Prop :=
  ∀ x, Lose K [q] (put a X x)

def Ordered (Y X : Finset ℕ) (q : Block) : Prop :=
  Disjoint Y (remaining X q) ∧ Disjoint X (q.1 ∪ q.2) ∧ Disjoint q.1 q.2

def Budget (d k s : ℕ) : Prop :=
  ∀ (f : CNF) (Y X : Finset ℕ) (q : Block) (a : Assignment),
    Width f d → Ordered Y X q → vars f.toFinset ⊆ Y ∪ remaining X q →
    X.card + q.2.card ≤ k → Fails X q f.toFinset a →
    ∃ I ⊆ Y, I.card ≤ s ∧ ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b

structure Model where
  Γ : Type
  Λ : Type
  [alphabet : Fintype Γ]
  [states : Fintype Λ]
  [blank : Inhabited Γ]
  [initial : Inhabited Λ]
  input : Bool ↪ Γ
  nonblank : ∀ b, input b ≠ default
  table : Turing.TM0.Machine Γ Λ
  answer : Λ → Bool

attribute [instance] Model.alphabet Model.states Model.blank Model.initial

def Halts (m : Model) (w : List Bool) (b : Bool) (bound : ℕ) : Prop :=
  ∃ k ≤ bound, ∃ c : Turing.TM0.Cfg m.Γ m.Λ,
    (flip bind (Turing.TM0.step m.table))^[k] (some (Turing.TM0.init (w.map m.input))) =
      some c ∧ Turing.TM0.step m.table c = none ∧ m.answer c.q = b

def Outputs (m : Model) (x y : List Bool) (bound : ℕ) : Prop :=
  ∃ k ≤ bound, ∃ c : Turing.TM0.Cfg m.Γ m.Λ,
    (flip bind (Turing.TM0.step m.table))^[k] (some (Turing.TM0.init (x.map m.input))) =
      some c ∧ Turing.TM0.step m.table c = none ∧ c.Tape = Turing.Tape.mk₁ (y.map m.input)

def frame {α : Type} (put : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (put a ++ frame put as)

def number (n : ℕ) : List Bool := frame (fun b => [b]) (Computability.encodeNat n)

def clauseWord (c : List Literal) : List Bool := frame (fun l => number l.1 ++ [l.2]) c

abbrev Instance := List (Bool × Bool) × CNF

def instanceWord (p : Instance) : List Bool :=
  frame (fun t => [t.1, t.2]) p.1 ++ frame clauseWord p.2

def tagged (tags : List (Bool × Bool)) (t : Bool × Bool) : Finset ℕ :=
  (range tags.length).filter fun i => tags[i]? = some t

def Legal (d : ℕ) (p : Instance) : Prop :=
  ∀ c ∈ p.2, c.length ≤ d ∧ ∀ l ∈ c, l.1 < p.1.length

def GameTrue (p : Instance) : Prop :=
  ∀ y, ∃ x, ∀ u, ∃ v, eval p.2 (step (step (fun _ => false)
    (tagged p.1 (false, false), tagged p.1 (false, true)) y x)
    (tagged p.1 (true, false), tagged p.1 (true, true)) u v) = true

def existential (p : Instance) : ℕ :=
  (tagged p.1 (false, true)).card + (tagged p.1 (true, true)).card

def Accepts (d : ℕ) (w : List Bool) : Prop :=
  ∃ p, instanceWord p = w ∧ Legal d p ∧ GameTrue p

open Classical in
noncomputable def decodedCount (w : List Bool) : ℕ :=
  if h : ∃ p, instanceWord p = w then existential h.choose else 0

abbrev Three (n M : ℕ) := Fin M → Fin 3 → Fin n × Bool

def source {n M : ℕ} (f : Three n M) : CNF :=
  (List.finRange M).map fun i => (List.finRange 3).map fun l => ((f i l).1.val, (f i l).2)

def sourceWord {n M : ℕ} (f : Three n M) : List Bool :=
  frame (fun b => [b]) (List.replicate n false) ++ frame clauseWord (source f)

def HasSolution {n M : ℕ} (f : Three n M) : Prop :=
  ∃ a : Fin n → Bool, ∀ i, ∃ l, a (f i l).1 = (f i l).2

/-- R0041 Sharp certificates for failed first moves at every width: for d ≥ 3, e = 1+(d−1)(d−2)
  and k ≥ 7(d−2)²+8(d−2)+5: for every closed CNF of width at most d over disjoint blocks ∀Y ∃X
  ∀U ∃V with |X|+|V| ≤ k and every assignment under which ∃X ∀U ∃V is false, it stays false on
  the whole subcube fixed by at most (1+2(2d+3)^(d−2))·d·(k+1)^e positions of Y, and no budget
  s with (2(7(d−2)²+8(d−2)+5))^e·s < k^e suffices for all such formulas -/
def SharpWidth : Prop :=
  ∀ d k : ℕ, 3 ≤ d → 7 * (d - 2) ^ 2 + 8 * (d - 2) + 5 ≤ k →
    Budget d k ((1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2))) ∧
    ∀ s, (2 * (7 * (d - 2) ^ 2 + 8 * (d - 2) + 5)) ^ (1 + (d - 1) * (d - 2)) * s <
      k ^ (1 + (d - 1) * (d - 2)) → ¬ Budget d k s

/-- R0042 OR encodings with one more alternation at every width: for every h ≥ 1 and every m
  some CNF of width at most h+2 with all its variables among m^(1+h(h+1)) inputs and blocks ∃X
  ∀U ∃V, the four sets pairwise disjoint and |X|+|V| = (4h²+4h+3)m+3h²+4h+2, is true exactly
  when one of the inputs is true -/
def WideOr : Prop :=
  ∀ h m : ℕ, 1 ≤ h → ∃ (f : CNF) (Y X : Finset ℕ) (q : Block),
    Width f (h + 2) ∧ Ordered Y X q ∧ vars f.toFinset ⊆ Y ∪ remaining X q ∧
      Y.card = m ^ (1 + h * (h + 1)) ∧
      X.card + q.2.card = (4 * h ^ 2 + 4 * h + 3) * m + 3 * h ^ 2 + 4 * h + 2 ∧
      ∀ a : Assignment, ¬ Fails X q f.toFinset a ↔ ∃ i ∈ Y, a i = true

/-- R0043 Single-tape algorithm for four-block QBF with few existential variables: for d ≥ 3 and
  e = 1+(d−1)(d−2) some Mathlib TM0 machine with finitely many states and symbols, run on any
  binary word w, halts within 2^(c·(k+1)^e)·P(|w|) steps for a natural c and a polynomial P
  depending only on d, and accepts, as read from its halting state, exactly the words that
  encode, in a prefix-free binary code with indices in binary, a tagged instance (a list of
  tags Y, X, U or V and a CNF) of width d (every clause has at most d literals counted with
  repetition and only indices below the length of the list) whose closed game ∀Y ∃X ∀U ∃V is
  true; k is the number of entries tagged X or V in the list of the tagged instance that w
  encodes, whether the CNF uses them or not (0 if w encodes none) -/
def TapeSolver : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ (m : Model) (c : ℕ) (P : Polynomial ℕ), ∀ w : List Bool, ∃ b : Bool,
    Halts m w b (2 ^ (c * (decodedCount w + 1) ^ (1 + (d - 1) * (d - 2))) * P.eval w.length) ∧
      (b = true ↔ Accepts d w)

/-- R0044 Reduction from 3-SAT to four-block QBF with k^e linear in the number of clauses: for d
  ≥ 3, e = 1+(d−1)(d−2) and B_d = (2(7(d−2)²+8(d−2)+5))^e some Mathlib TM0 machine with
  finitely many states and symbols, run on the word w of any 3-CNF with n variables (n written
  in unary, indices in binary) and M ≥ 1 clauses of three literals each (repeats allowed),
  halts within P(|w|) steps with exactly the word of a tagged instance of width d (as in
  R0043) on its tape (head on its first symbol, every other cell blank) whose closed game ∀Y
  ∃X ∀U ∃V is true exactly when the 3-CNF is unsatisfiable, whose number k of entries tagged X
  or V satisfies k^e ≤ B_d·M and whose word has length at most Q(n+M), for polynomials P and Q
  depending only on d; consequently, for every natural c and every nondecreasing g : ℕ → ℕ, if
  some such machine, run on the word w of every tagged instance of width d, halts within
  2^(g(k^e))·R(|w|) steps for a polynomial R with a halting state that tells whether its
  closed game is true, then some such machine decides, within 2^(g(B_d·c·n))·P′(n) steps for a
  polynomial P′, whether the word of any 3-CNF with n variables and 1 ≤ M ≤ c·n clauses is
  satisfiable -/
def TapeReduction : Prop :=
  ∀ d : ℕ, 3 ≤ d → (∃ (m : Model) (P Q : Polynomial ℕ),
    ∀ (n M : ℕ) (f : Three n M), 0 < M → ∃ p : Instance,
      Outputs m (sourceWord f) (instanceWord p) (P.eval (sourceWord f).length) ∧
      Legal d p ∧ (GameTrue p ↔ ¬ HasSolution f) ∧
      existential p ^ (1 + (d - 1) * (d - 2)) ≤
        (2 * (7 * (d - 2) ^ 2 + 8 * (d - 2) + 5)) ^ (1 + (d - 1) * (d - 2)) * M ∧
      (instanceWord p).length ≤ Q.eval (n + M)) ∧
    ∀ (c : ℕ) (g : ℕ → ℕ), Monotone g →
      (∃ (m : Model) (P : Polynomial ℕ), ∀ p : Instance, Legal d p → ∃ b : Bool,
        Halts m (instanceWord p) b
          (2 ^ g (existential p ^ (1 + (d - 1) * (d - 2))) * P.eval (instanceWord p).length) ∧
        (b = true ↔ GameTrue p)) →
      ∃ (m : Model) (P : Polynomial ℕ), ∀ (n M : ℕ) (f : Three n M), 0 < M → M ≤ c * n →
        ∃ b : Bool, Halts m (sourceWord f) b
          (2 ^ g ((2 * (7 * (d - 2) ^ 2 + 8 * (d - 2) + 5)) ^ (1 + (d - 1) * (d - 2)) * c * n) *
            P.eval n) ∧
        (b = true ↔ HasSolution f)

end B0013.Statements
