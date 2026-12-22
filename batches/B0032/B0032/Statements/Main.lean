module

public import B0025.Statements.Main
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace B0032.Statements
open B0025.Statements

def explicitBound (M : ℕ) : ℕ := (fun l => 4 ^ (M * l ^ (2 * M)) + 1)^[M] 1 + 1

def Works (M B : ℕ) : Prop := ∀ N k : ℕ, B ≤ N → (HasScheme M N k ↔ 2 * (M / 2) + 1 ≤ k)

/-- R0073 Explicit and, for odd M and for M = 2, least grid side lengths from which proper stable
  compression of one-sided thresholds on single coordinates needs exactly 2⌊M/2⌋ + 1 examples: let
  H_{M, N} be the class of indicator functions of the sets {x : x_j ≥ a} in {0, …, N−1}^M, for j < M
  and 0 ≤ a ≤ N; a proper stable compression scheme of size k for H_{M, N} assigns to each sample s
  realisable by H_{M, N} a subsample κ(s) of at most k examples and some ρ(s) in H_{M, N} consistent
  with s, such that ρ(t) = ρ(s) whenever κ(s) ⊆ t ⊆ s; say that B works for M if for every N ≥ B the
  least size of such a scheme is 2⌊M/2⌋ + 1; then for every M ≥ 1 the number g^M(1) + 1 works for M,
  where g(u) = 4^(M·u^(2M)) + 1 and g^M is the M-fold iterate of g; the least number that works for
  M is 1 for M = 1, 3 for odd M ≥ 3 and 5 for M = 2; and 3 does not work for even M ≥ 2 -/
def ExplicitThreshold : Prop :=
  (∀ M : ℕ, 0 < M → Works M (explicitBound M)) ∧
  Works 1 1 ∧ ¬ Works 1 0 ∧
  (∀ M : ℕ, M % 2 = 1 → 3 ≤ M → Works M 3 ∧ ¬ Works M 2) ∧
  (∀ M : ℕ, 0 < M → M % 2 = 0 → ¬ Works M 3) ∧
  Works 2 5 ∧ ¬ Works 2 4

end B0032.Statements
