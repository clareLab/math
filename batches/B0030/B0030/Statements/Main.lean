module

public import B0025.Statements.Main

@[expose] public section

namespace B0030.Statements
open B0025.Statements

/-- R0071 Proper stable compression of one-sided thresholds on single coordinates of large grids
  needs exactly 2⌊M/2⌋ + 1 examples: for all natural numbers M, N and k, let the grid [N]^M be the
  set of maps x from {0, …, M−1} to {0, …, N−1} and let H_{M, N} be the class of functions h_{j, a}
  from the grid to {true, false}, for j < M and 0 ≤ a ≤ N, with h_{j, a}(x) true exactly if a ≤ x_j
  (so a = 0 gives the constant function true and a = N the constant function false); a labelled
  example (x, y), with x in the grid and y true or false, is fitted by h in H_{M, N} when h(x) = y;
  a sample is a finite set of labelled examples and is realisable if some h in H_{M, N} fits all of
  them; a proper stable compression scheme of size k maps each realisable sample s to a subsample
  κ(s) ⊆ s of at most k examples and to some ρ(s) in H_{M, N} that fits every example of s, such
  that ρ(t) = ρ(s) for every sample t with κ(s) ⊆ t ⊆ s; then for every M ≥ 1 there is a natural
  number B such that for all N ≥ B and all natural numbers k such a scheme of size k exists if and
  only if 2⌊M/2⌋ + 1 ≤ k -/
def LargeGridCompression : Prop :=
  ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ N k : ℕ, B ≤ N → (HasScheme M N k ↔ 2 * (M / 2) + 1 ≤ k)

end B0030.Statements
