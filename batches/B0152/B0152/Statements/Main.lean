module

public import B0073.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace B0152.Statements

open B0073
open scoped ENNReal

universe u

/-- R0369 Near-logarithmic separation from characteristic zero for nonempty finite sets of prime
  characteristics, extending R0157 and R0178: for every nonempty finite set P of primes there are
  connected simple undirected networks N_k, k ≥ 2, with unit edge capacities shared by both
  directions, multiple-unicast sessions between pairwise distinct leaf terminals and 6 k log k ≤ log
  |V(N_k)| ≤ (31 + log₂(99|P|) + 5 log₂(6(2|P| + 3)|P|(max P)²)) k log k, whose linear coding
  capacity over every field of characteristic p ∈ P is 1, attained by a linear code delivering n =
  2⌈log_p k³⌉ symbols per session with at most n uses per edge, and whose linear coding capacity
  over every field of characteristic zero and fractional multicommodity flow rate are at most (5|P|
  − 2 + (1158/k + 2304/k²)|P|)/(k + 3) -/
def PrimeCharacteristicsSeparation : Prop :=
  ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
    ∃ N : ℕ → Network, ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      6 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤
        (31 + Real.logb 2 (99 * P.card) +
          5 * Real.logb 2 (6 * (2 * P.card + 3) * P.card * ((P.sup id : ℕ) : ℝ) ^ 2)) *
          (k * Real.log k) ∧
      (∀ p ∈ P, ∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧
          (N k).AchievesRate K (2 * Nat.clog p (k ^ 3)) (2 * Nat.clog p (k ^ 3))) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤
          ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) /
            (k + 3))) ∧
      (N k).fractionalFlowRate ≤
        ENNReal.ofReal ((5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) / (k + 3))

/-- R0370 Exact linear coding capacity in characteristic zero for the 157-session network of R0156:
  its fractional multicommodity flow rate is 147/157, there are positive integers m and n with m/n =
  147/157 such that over every field there is a linear code delivering m symbols per session with at
  most n uses per edge, and its linear coding capacity over every field of characteristic zero is
  147/157 -/
def BravermanHeExactCapacity : Prop :=
  BravermanHe.network.fractionalFlowRate = 147 / 157 ∧
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ 157 * m = 147 * n ∧
      ∀ (F : Type u) [Field F], BravermanHe.network.AchievesRate F m n) ∧
    ∀ (K : Type u) [Field K] [CharZero K],
      BravermanHe.network.linearCodingCapacity K = 147 / 157

end B0152.Statements
