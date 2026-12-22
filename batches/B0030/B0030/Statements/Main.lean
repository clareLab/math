module

public import B0025.Statements.Main

@[expose] public section

namespace B0030.Statements
open B0025.Statements

/-- R0071 Proper stable compression of one-sided thresholds on single coordinates of large grids
  needs exactly 2⌊M/2⌋ + 1 examples: for every M ≥ 1 there is a natural number B such that for all N
  ≥ B and all natural numbers k the class of the indicators of the sets {x : a ≤ x_j} in {0, …,
  N−1}^M, for j < M and 0 ≤ a ≤ N, has a proper stable compression scheme of size k if and only if
  2⌊M/2⌋ + 1 ≤ k, where stable means that the output hypothesis is unchanged when examples outside
  the compressed subsample are removed -/
def LargeGridCompression : Prop :=
  ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ N k : ℕ, B ≤ N → (HasScheme M N k ↔ 2 * (M / 2) + 1 ≤ k)

end B0030.Statements
