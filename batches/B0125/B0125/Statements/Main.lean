module

public import B0015.Statements.Main
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace B0125.Statements

open B0015.Statements

def VarsBelow (n : ℕ) (G : CNF) : Prop := ∀ c ∈ G, ∀ l ∈ c, l.1 < n

def powTwoAbove (n : ℕ) : ℕ := 2 ^ (Nat.log2 (n + 3) + 1)

def querySize (n : ℕ) : ℕ := n + 1 + 4 * powTwoAbove n + 2 * powTwoAbove n ^ 2

def queryCount (n : ℕ) : ℕ :=
  if n ≤ 2 * (Nat.log2 (n + 3) + 1) then 0
  else (n - 2 * (Nat.log2 (n + 3) + 1) - 1) * (2 * powTwoAbove n ^ 2 - 1) + 1

def Admissible (ρ : ℕ → ℕ) : Prop :=
  ∀ n, 2 * ρ (querySize n) + n + 3 < querySize n + powTwoAbove n

def NonBackboneAtMost (N b : ℕ) (G : CNF) : Prop :=
  ∃ E : Finset ℕ, E.card ≤ b ∧ ∀ a a' : ℕ → Bool, holds a G = true → holds a' G = true →
    ∀ i < N, i ∉ E → a i = a' i

def RadiusOnSmallNonBackbone (ρ : ℕ → ℕ) (oracle : CNF → ℕ → Bool) : Prop :=
  ∀ (N : ℕ) (G : CNF), Exact3 N G → vars G = Finset.range N → Sat G →
    NonBackboneAtMost N (Nat.sqrt (N / 2)) G →
      ∃ x : Fin N → Bool, Solution N G x ∧ hammingDist (fun i : Fin N => oracle G i) x ≤ ρ N

/-- R0300 Half-radius search for 3-SAT with exact query counts for every oracle and a weaker
  promise: there is an adaptive oracle algorithm as in R0047, run for 16(L + 3)³ rounds on a
  formula whose unary encoding has length L, such that for every oracle that answers each CNF
  query with one bit for each index from 0 to its largest variable index and every CNF G, with v
  one more than the largest variable index of G (0 if there is none) and m = 2^e the least power
  of two above v + 3: it makes exactly 0 queries if v ≤ 2e and (v - 2e - 1)(2m² - 1) + 1 queries
  otherwise, any number of rounds at least this count gives the same answers, it then stops,
  every answer has exactly v + 1 + 4m + 2m² bits, every output is a satisfying assignment of G,
  as bits for variables 0, 1, ... with missing bits false, and if every variable index of G is
  below n there are at most 8n(n + 3)² queries, each answered with at most 8(n + 3)² + 9n + 25
  bits; for k ≥ 4 and n = 2^k - 3 some CNF with every variable index below n makes it, for every
  oracle, ask at least 8n(n + 3)² - 8(2k + 3)(n + 3)² - n queries, each answered with exactly
  8(n + 3)² + 9n + 25 bits; ρ(N) = ⌊N/2⌋ is admissible, where ρ : ℕ → ℕ is admissible if
  2ρ(N) + n + 3 < N + m for every n, with m the least power of two above n + 3 and
  N = n + 1 + 4m + 2m²; and for every admissible ρ and every oracle as above that answers every
  satisfiable exact-3 CNF (three distinct variables in each clause) on exactly the variables
  0, ..., N - 1 with at most ⌊√⌊N/2⌋⌋ of them outside its backbone within Hamming distance ρ(N)
  of a satisfying assignment, it outputs something on an exact-3 CNF exactly when that CNF is
  satisfiable -/
def HalfRadiusSearchEveryOracle : Prop :=
  ∃ M : Adaptive, M.Poly ∧ M.calls = 16 * (Polynomial.X + 3) ^ 3 ∧
    (∀ (oracle : CNF → ℕ → Bool) (G : CNF),
      (M.transcript oracle G).length = queryCount (varCount G) ∧
      (∀ k, queryCount (varCount G) ≤ k → M.replies oracle G k = M.transcript oracle G) ∧
      M.next G (M.transcript oracle G) = none ∧
      (∀ y ∈ M.transcript oracle G, y.length = querySize (varCount G)) ∧
      (∀ w, M.out G (M.transcript oracle G) = some w → holds (wordBit w) G = true) ∧
      (∀ n, VarsBelow n G →
        (M.transcript oracle G).length ≤ 8 * n * (n + 3) ^ 2 ∧
        ∀ y ∈ M.transcript oracle G, y.length ≤ 8 * (n + 3) ^ 2 + 9 * n + 25)) ∧
    (∀ k n, 4 ≤ k → n + 3 = 2 ^ k → ∃ G : CNF, VarsBelow n G ∧ ∀ oracle : CNF → ℕ → Bool,
      8 * n * (n + 3) ^ 2 ≤ (M.transcript oracle G).length + 8 * (2 * k + 3) * (n + 3) ^ 2 + n ∧
      ∀ y ∈ M.transcript oracle G, y.length = 8 * (n + 3) ^ 2 + 9 * n + 25) ∧
    Admissible (fun N => N / 2) ∧
    (∀ ρ : ℕ → ℕ, Admissible ρ → ∀ oracle : CNF → ℕ → Bool, RadiusOnSmallNonBackbone ρ oracle →
      ∀ (n : ℕ) (G : CNF), Exact3 n G →
        ((∃ w, M.out G (M.transcript oracle G) = some w) ↔ Sat G))

end B0125.Statements
