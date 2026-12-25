module

public import B0073.Statements.Main

@[expose] public section

namespace B0083

open B0073 Filter Topology

namespace Statements

universe u

/-- R0187 Near-logarithmic separation of characteristic p from characteristic zero for linear coding
  in undirected networks of maximum degree three: for every prime p there are connected simple
  undirected networks N_k, k ≥ 2, of maximum degree at most three, with unit edge capacities shared
  by both directions, multiple-unicast sessions between pairwise distinct leaf terminals and log
  |V(N_k)| = Θ(k log k), and a sequence ε_k → 0 such that the linear coding capacity of N_k over
  every field of characteristic p is 1 and is attained, and its linear coding capacity over every
  field of characteristic zero and its fractional multicommodity flow rate are at most (3 + ε_k)/(k
  + 3) -/
def CharacteristicSeparationDegreeThree : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (ε : ℕ → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e =>
        ((N k).ends e).1 = v ∨ ((N k).ends e).2 = v).card ≤ 3) ∧
      c₁ * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤ c₂ * (k * Real.log k) ∧
      (∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (N k).AchievesRate K n n) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + ε k) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + ε k) / (k + 3))

end Statements

end B0083
