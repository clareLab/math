module

public import B0025.Statements.Main
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0032.Statements
open B0025.Statements

def explicitBound (M : ℕ) : ℕ := (fun l => 4 ^ (M * l ^ (2 * M)) + 1)^[M] 1 + 1

def Sat (M B : ℕ) : Prop := ∀ N k : ℕ, B ≤ N → (HasScheme M N k ↔ 2 * (M / 2) + 1 ≤ k)

/-- R0073 Explicit grid side lengths from which proper stable compression of one-sided thresholds
  on single coordinates needs exactly 2⌊M/2⌋ + 1 examples, and the least such side lengths for odd
  M and for M = 2: for all natural numbers M, N and k, let the grid [N]^M be the set of maps x
  from {0, …, M−1} to {0, …, N−1} and let H_{M, N} be the class of functions h_{j, a} from the
  grid to {true, false}, for j < M and 0 ≤ a ≤ N, with h_{j, a}(x) true exactly if a ≤ x_j (so
  a = 0 gives the constant function true and a = N the constant function false); a labelled
  example (x, y), with x in the grid and y true or false, is fitted by h in H_{M, N} when
  h(x) = y; a sample is a finite set of labelled examples and is realisable if some h in H_{M, N}
  fits all of them; a proper stable compression scheme of size k maps each realisable sample s to
  a subsample κ(s) ⊆ s of at most k examples and to some ρ(s) in H_{M, N} that fits every example
  of s, such that ρ(t) = ρ(s) for every sample t with κ(s) ⊆ t ⊆ s; say that a natural number B
  works for M if for all N ≥ B and all natural numbers k such a scheme of size k exists if and
  only if 2⌊M/2⌋ + 1 ≤ k; then for every M ≥ 1 the number g^M(1) + 1 works for M, where
  g(u) = 4^(M·u^(2M)) + 1 and g^M is the M-fold iterate of g; for M = 1 the number 1 works and 0
  does not; for odd M ≥ 3 the number 3 works and 2 does not; for even M ≥ 2 the number 3 does not
  work; and for M = 2 the number 5 works and 4 does not -/
def ExplicitThreshold : Prop :=
  (∀ M : ℕ, 0 < M → Sat M (explicitBound M)) ∧
  Sat 1 1 ∧ ¬ Sat 1 0 ∧
  (∀ M : ℕ, M % 2 = 1 → 3 ≤ M → Sat M 3 ∧ ¬ Sat M 2) ∧
  (∀ M : ℕ, 0 < M → M % 2 = 0 → ¬ Sat M 3) ∧
  Sat 2 5 ∧ ¬ Sat 2 4

end B0032.Statements
