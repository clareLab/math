module

public import B0046.Statements.Main
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace B0137

open B0046

noncomputable section

def momentVectors {n : ℕ} (k : ℕ) (S : Family n) :
    Set ({A : Finset (Fin n) // A.card < k} → ℚ) :=
  {y | ∃ r : (U : Finset (Fin n)) → Partial U → ℤ, (∀ U t, r U t ≠ 0 → S U t) ∧
    (∀ U W : Finset (Fin n), U.card ≤ k → W.card ≤ k →
      marginal (Finset.inter_subset_left : U ∩ W ⊆ U) (r U) =
        marginal (Finset.inter_subset_right : U ∩ W ⊆ W) (r W)) ∧
    ∀ A, y A = ↑(r A.1 fun _ => true)}

def momentRank {n : ℕ} (k : ℕ) (S : Family n) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (momentVectors k S))

end

namespace Statements

/-- R0333 The rounds of R0034 and the iterates of R0103 are constant from step j + d + 1 on, d the
  rank of the moments of step j: for every n and k, let d(S), for a family S of partial assignments
  on n variables, be the dimension of the rational span of the vectors (r_A(1, …, 1))_{|A| < k} over
  all integer weightings r supported in S whose marginals on U ∩ W agree for all sets U, W of at
  most k variables; then d(S) ≤ Σ_{i<k} C(n, i) for every S, and for every CNF on n variables and
  every j, with S round j of R0034 and N = j + d(S) + 1, every round r ≥ N equals round N and round
  N is empty exactly when cohomological k-consistency rejects the CNF; the same holds for the
  iterates of the operator of R0103 on the partial assignments of at most k variables that satisfy
  every clause they cover, with S iterate j -/
def MomentRankStabilization : Prop :=
  ∀ n k : ℕ, (∀ S : Family n, momentRank k S ≤ ∑ i ∈ Finset.range k, n.choose i) ∧
    ∀ (F : CNF n) (j : ℕ),
      (∀ N : ℕ, N = j + momentRank k (rounds F k j) + 1 →
        (∀ r : ℕ, N ≤ r → rounds F k r = rounds F k N) ∧
        (Vanishes (rounds F k N) ↔ ¬ CohomologicallyConsistent F k)) ∧
      (∀ N : ℕ, N = j + momentRank k ((operator k)^[j] (partialSolutions F k)) + 1 →
        (∀ r : ℕ, N ≤ r → (operator k)^[r] (partialSolutions F k) =
          (operator k)^[N] (partialSolutions F k)) ∧
        (Vanishes ((operator k)^[N] (partialSolutions F k)) ↔ ¬ CohomologicallyConsistent F k))

end Statements

end B0137
