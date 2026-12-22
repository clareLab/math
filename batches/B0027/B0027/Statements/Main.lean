module

public import B0027.Statements.Basic

@[expose] public section

namespace B0027.Statements
open B0023.Statements

/-- R0067 Strongly stable proper compression of tuples of point functions needs exactly ⌈b(n−1)/2⌉
  examples: for all natural numbers n ≥ 1, b and k, the class on b disjoint copies of {0, …, n−1}
  whose hypotheses label exactly one point of each copy true has a proper stable compression scheme
  of size k that is strongly stable if and only if b(n−1) ≤ 2k, where stable means that the output
  hypothesis is unchanged when examples outside the compressed subsample are removed, and strongly
  stable that the compressed subsample is unchanged as well -/
def StrongProperStableCompression : Prop :=
  ∀ n b k : ℕ, 0 < n →
    (Nonempty (StrongCompression (Fin b) (point (X := Fin n)) k) ↔ b * (n - 1) ≤ 2 * k)

/-- R0068 Equal VC dimension and hollow star number with proper stable compression sizes more than
  any constant factor apart: let A_m and B_m be the classes whose hypotheses label exactly one point
  of each block true on the disjoint unions of m blocks of m points and of one block of m points and
  m − 1 blocks of 2 points respectively; stable means that the output hypothesis is unchanged when
  examples outside the compressed subsample are removed, and strongly stable that the compressed
  subsample is unchanged as well; for every natural number c there is m ≥ 2 such that A_m and B_m
  both have VC dimension m and hollow star number m, B_m has a proper stable compression scheme of
  size m that is strongly stable, and every proper stable compression scheme of size k for A_m has
  c·m < k -/
def TwoFamilies : Prop :=
  ∀ c : ℕ, ∃ m, 2 ≤ m ∧
    vcDimOf (evalA m) = m ∧ vcDimOf (evalB m) = m ∧
    HollowStarNumber (evalA m) m ∧ HollowStarNumber (evalB m) m ∧
    Nonempty (StrongCompression Unit (fitsOf (evalB m)) m) ∧
    ∀ k, Nonempty (Compression Unit (fitsOf (evalA m)) k) → c * m < k

end B0027.Statements
