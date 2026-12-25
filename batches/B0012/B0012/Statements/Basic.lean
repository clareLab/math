module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace B0012.Statements

open Finset

abbrev Literal := ℕ × Bool

abbrev CNF := List (List Literal)

abbrev Assignment := ℕ → Bool

def eval (f : CNF) (a : Assignment) : Bool :=
  f.all fun c => c.any fun l => a l.1 == l.2

def Width (f : CNF) (d : ℕ) : Prop := ∀ c ∈ f, c.length ≤ d

def Completes (f : CNF) (V : Finset ℕ) (a : Assignment) : Prop :=
  ∃ b : Assignment, (∀ i, i ∉ V → a i = b i) ∧ eval f b = true

def radius (k d : ℕ) : ℕ := ∑ j ∈ range d, (d - j) * k.choose j

def Holds (c : List Literal) (a : Assignment) : Prop :=
  (c.any fun l => a l.1 == l.2) = true

def AgreeOff (E : ℕ → Prop) (a b : Assignment) : Prop :=
  ∀ i, ¬ E i → a i = b i

abbrev ClauseSet := Finset (List Literal)

abbrev Block := Finset ℕ × Finset ℕ

def put (a : Assignment) (S : Finset ℕ) (v : Assignment) : Assignment :=
  fun i => if i ∈ S then v i else a i

def step (a : Assignment) (p : Block) (y x : Assignment) : Assignment :=
  put (put a p.1 y) p.2 x

def scope : List Block → Finset ℕ
  | [] => ∅
  | p :: ps => p.1 ∪ (p.2 ∪ scope ps)

def exist : List Block → Finset ℕ
  | [] => ∅
  | p :: ps => p.2 ∪ exist ps

def vars (K : ClauseSet) : Finset ℕ :=
  K.biUnion fun c => (c.map Prod.fst).toFinset

def Falsified (K : ClauseSet) (a : Assignment) : Prop :=
  ∃ c ∈ K, ¬ Holds c a

def Lose (K : ClauseSet) : List Block → Assignment → Prop
  | [], a => Falsified K a
  | p :: ps, a => ∃ y, ∀ x, Lose K ps (step a p y x)

def bound (k d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => (2 * (k + d * bound k d t) + 1) ^ d

def NonTautological (c : List Literal) : Prop :=
  ∀ l ∈ c, (l.1, !l.2) ∉ c

instance (c : List Literal) : Decidable (NonTautological c) :=
  inferInstanceAs (Decidable (∀ l ∈ c, (l.1, !l.2) ∉ c))

def accept (d h : ℕ) (K : ClauseSet) (c : List Literal) : Prop :=
  ∀ A ∈ c.toFinset.powerset, (K.filter fun e => A ⊆ e.toFinset).card < (h + 1) ^ (d - A.card)

instance (d h : ℕ) (K : ClauseSet) (c : List Literal) : Decidable (accept d h K c) :=
  inferInstanceAs (Decidable (∀ A ∈ c.toFinset.powerset,
    (K.filter fun e => A ⊆ e.toFinset).card < (h + 1) ^ (d - A.card)))

def pack (d h : ℕ) : CNF → ClauseSet
  | [] => ∅
  | c :: f =>
    if NonTautological c ∧ accept d h (pack d h f) c then insert c (pack d h f) else pack d h f

def reduce (f : CNF) (k d t : ℕ) : ClauseSet :=
  pack d (2 * (k + d * bound k d t)) f

def trim (V : Finset ℕ) (ps : List Block) : List Block :=
  ps.map fun p => (p.1 ∩ V, p.2 ∩ V)

def plays : List Block → ℕ
  | [] => 1
  | p :: ps => 2 ^ p.1.card * 2 ^ p.2.card * plays ps

def remaining (X : Finset ℕ) (q : Block) : Finset ℕ :=
  X ∪ scope [q]

def Fails (X : Finset ℕ) (q : Block) (K : ClauseSet) (a : Assignment) : Prop :=
  ∀ x, Lose K [q] (put a X x)

def Ordered (Y X : Finset ℕ) (q : Block) : Prop :=
  Disjoint Y (remaining X q) ∧ Disjoint X (q.1 ∪ q.2) ∧ Disjoint q.1 q.2

def CertificateBound (k s : ℕ) : Prop :=
  ∀ (f : CNF) (Y X : Finset ℕ) (q : Block) (a : Assignment),
    Width f 3 → Ordered Y X q → vars f.toFinset ⊆ Y ∪ remaining X q →
    (X ∪ q.2).card ≤ k → Fails X q f.toFinset a →
    ∃ I ⊆ Y, I.card ≤ s ∧ ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b

/-- R0037 Small false cores for bounded-round QBF: let B_0 = 1 and B_{i+1} = (2(k+d·B_i)+1)^d; if a
  set of clauses of width at most d is false, for given values of its free variables, under a prefix
  of t rounds ∀U_i ∃E_i whose existential blocks have at most k variables together, then at most B_t
  of its clauses are already false under the same prefix and values, and every first move on U_1
  that wins against all replies on E_1 still wins on the whole subcube fixed by at most d·B_t
  positions of U_1 -/
def SmallCores : Prop :=
  (∀ (K : ClauseSet) (ps : List Block) (d k : ℕ) (a : Assignment),
    (∀ c ∈ K, c.length ≤ d) → (exist ps).card ≤ k → Lose K ps a →
      ∃ R ⊆ K, R.card ≤ bound k d ps.length ∧ Lose R ps a) ∧
  ∀ (K : ClauseSet) (p : Block) (ps : List Block) (d k : ℕ) (a y : Assignment),
    (∀ c ∈ K, c.length ≤ d) → (exist (p :: ps)).card ≤ k → (∀ x, Lose K ps (step a p y x)) →
      ∃ I ⊆ p.1, I.card ≤ d * bound k d (ps.length + 1) ∧
        ∀ y' : Assignment, (∀ i ∈ I, y' i = y i) → ∀ x, Lose K ps (step a p y' x)

/-- R0038 Polynomial-size kernel for QBF with few existential variables at fixed width and depth:
  with B_t as in R0037 and h = 2(k+d·B_t), scanning a CNF of width at most d from its last clause
  and keeping each non-tautological clause when, for every set A of its literals, fewer than
  (h+1)^(d−|A|) kept clauses contain A, keeps at most B_{t+1} clauses on at most d·B_{t+1}
  variables, with the same truth value as the CNF under every prefix of t rounds ∀U_i ∃E_i that
  covers all its variables and whose existential blocks have at most k variables together, once the
  prefix is restricted to the kept variables; exhaustive play on the kept formula then takes at most
  2^(2t·d·B_{t+1}) complete plays -/
def PolyKernel : Prop :=
  ∀ (f : CNF) (ps : List Block) (d k : ℕ) (a : Assignment), Width f d →
    let L := reduce f k d ps.length
    L.card ≤ bound k d (ps.length + 1) ∧ (vars L).card ≤ d * bound k d (ps.length + 1) ∧
      (vars f.toFinset ⊆ scope ps → (exist ps).card ≤ k →
        (Lose f.toFinset ps a ↔ Lose L (trim (vars L) ps) a)) ∧
      plays (trim (vars L) ps) ≤ 2 ^ (2 * ps.length * d * bound k d (ps.length + 1))

/-- R0039 Certificates for failed first moves in four-block QBF: for an existential block X and a
  later round ∀U ∃V in a CNF of width d ≥ 2 with |X ∪ V| ≤ k, every assignment under which ∃X ∀U ∃V
  is false keeps it false on the whole subcube fixed by at most
  (1+2(2d+3)^(d−2))·d·(k+1)^(1+(d−1)(d−2)) positions outside X, U and V occurring in the formula;
  for closed width-3 CNFs over disjoint blocks ∀Y ∃X ∀U ∃V, at most 57(k+1)^3 positions of Y
  suffice, and for k ≥ 36 no budget s with 22^3·s < k^3 suffices for all such formulas -/
def FailedMoves : Prop :=
  (∀ (f : CNF) (X : Finset ℕ) (q : Block) (d k : ℕ) (a : Assignment),
    Width f d → 2 ≤ d → (X ∪ q.2).card ≤ k → Fails X q f.toFinset a →
      ∃ I ⊆ vars f.toFinset, Disjoint I (remaining X q) ∧
        I.card ≤ (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) ∧
        ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b) ∧
  (∀ k, CertificateBound k (57 * (k + 1) ^ 3)) ∧
  ∀ k s, 36 ≤ k → 22 ^ 3 * s < k ^ 3 → ¬ CertificateBound k s

/-- R0040 OR encodings with one more alternation: for every m some CNF of width 3 with all its
  variables among m^3 inputs and blocks ∃X ∀U ∃V, the four sets pairwise disjoint and |X|+|V|
  ≤ 11m+7, is true exactly when one of the inputs is true, whereas with a single block ∃V of k
  variables at most R_3(k) = (k²+3k+6)/2 inputs are possible (R0024) -/
def OrEncoding : Prop :=
  (∀ m : ℕ, ∃ (f : CNF) (Y X : Finset ℕ) (q : Block),
    Width f 3 ∧ Ordered Y X q ∧ vars f.toFinset ⊆ Y ∪ remaining X q ∧
      Y.card = m ^ 3 ∧ X.card + q.2.card ≤ 11 * m + 7 ∧
      ∀ a : Assignment, ¬ Fails X q f.toFinset a ↔ ∃ i ∈ Y, a i = true) ∧
  ∀ (f : CNF) (V Y : Finset ℕ), Width f 3 →
    (∀ a : Assignment, Completes f V a ↔ ∃ i ∈ Y, a i = true) →
      Y.card ≤ (V.card ^ 2 + 3 * V.card + 6) / 2

end B0012.Statements
