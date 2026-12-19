module

public import B0013.Statements.Basic
public import B0012.Statements.Basic

@[expose] public section

namespace B0022.Statements

open B0013.Statements

def TwoBlocks (p : Instance) : Prop := ∀ t ∈ p.1, t.1 = false

def TwoGameTrue (p : Instance) : Prop :=
  ∀ y, ∃ x, eval p.2 (step (fun _ => false)
    (tagged p.1 (false, false), tagged p.1 (false, true)) y x) = true

def TwoGameAccepts (d : ℕ) (w : List Bool) : Prop :=
  ∃ p, instanceWord p = w ∧ Legal d p ∧ TwoBlocks p ∧ TwoGameTrue p

/-- R0061 Single-tape algorithm for two-block QBF with few existential variables: for d ≥ 2 some
  Mathlib TM0 machine with finitely many states and symbols, run on any binary word w, halts within
  2^(c·(k+1)^(d−1))·P(|w|) steps for a natural c and a polynomial P depending only on d, and
  accepts, as read from its halting state, exactly the words that encode, in the code of R0043, a
  tagged instance of width d (as in R0043) with only Y and X tags whose closed game ∀Y ∃X is true; k
  is the number of entries tagged X or V in the list of the tagged instance that w encodes, whether
  the CNF uses them or not (0 if w encodes none) -/
def TwoGameSolver : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (m : Model) (c : ℕ) (P : Polynomial ℕ), ∀ w : List Bool, ∃ b : Bool,
    Halts m w b (2 ^ (c * (decodedCount w + 1) ^ (d - 1)) * P.eval w.length) ∧
      (b = true ↔ TwoGameAccepts d w)

abbrev LabelledInstance := List ℕ × B0012.Statements.CNF

def labelledWord (p : LabelledInstance) : List Bool := frame number p.1 ++ frame clauseWord p.2

def labelBlock (labels : List ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range labels.length).filter fun i => labels[i]? = some j

def labelPrefix (t : ℕ) (labels : List ℕ) : List B0012.Statements.Block :=
  (List.range t).map fun i => (labelBlock labels (2 * i), labelBlock labels (2 * i + 1))

def LabelLegal (d t : ℕ) (p : LabelledInstance) : Prop :=
  (∀ j ∈ p.1, j < 2 * t) ∧ ∀ c ∈ p.2, c.length ≤ d ∧ ∀ l ∈ c, l.1 < p.1.length

def RoundGameTrue (t : ℕ) (p : LabelledInstance) : Prop :=
  ¬ B0012.Statements.Lose p.2.toFinset (labelPrefix t p.1) (fun _ => false)

def oddLabels (p : LabelledInstance) : ℕ := (p.1.filter fun j => j % 2 = 1).length

open Classical in
noncomputable def decodedOdd (w : List Bool) : ℕ :=
  if h : ∃ p, labelledWord p = w then oddLabels h.choose else 0

def RoundGameAccepts (d t : ℕ) (w : List Bool) : Prop :=
  ∃ p, labelledWord p = w ∧ LabelLegal d t p ∧ RoundGameTrue t p

/-- R0062 Single-tape algorithm for QBF with a fixed number of rounds and few existential variables:
  for d ≥ 1 and every t some Mathlib TM0 machine with finitely many states and symbols, run on any
  binary word w, halts within 2^(c·(k+1)^(d^t))·P(|w|) steps for a natural c and a polynomial P
  depending only on d and t, and accepts, as read from its halting state, exactly the words that
  encode, in the code of R0043 with labels in binary, a labelled instance (a list of natural numbers
  and a CNF) of width d (as in R0043) with all labels below 2t whose closed game ∀U_1 ∃E_1 … ∀U_t
  ∃E_t is true, where U_i and E_i are the entries labelled 2i−2 and 2i−1 (blocks may be empty); k is
  the number of entries with an odd label in the list of the labelled instance that w encodes,
  whether the CNF uses them or not (0 if w encodes none) -/
def RoundGameSolver : Prop :=
  ∀ d t : ℕ, 1 ≤ d → ∃ (m : Model) (c : ℕ) (P : Polynomial ℕ), ∀ w : List Bool, ∃ b : Bool,
    Halts m w b (2 ^ (c * (decodedOdd w + 1) ^ (d ^ t)) * P.eval w.length) ∧
      (b = true ↔ RoundGameAccepts d t w)

end B0022.Statements
