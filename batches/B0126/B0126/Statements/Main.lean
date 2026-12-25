module

public import B0073.Statements.Main
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Nth

@[expose] public section

universe u

namespace B0126

open B0073 Filter Topology
open scoped ENNReal

namespace Network

variable (N : B0073.Network)

def RoundAchievesRate (F : Type*) [Field F] (k T : ℕ) : Prop :=
  ∃ R : ℕ → List (N.Transmission F (N.S × Fin k)),
    (∀ τ < T, ∀ e, N.load (R τ) e ≤ N.cap e) ∧
    (∀ τ < T, ∀ t ∈ R τ,
      t.codingVector ∈ N.knowledge Prod.fst ((List.range τ).flatMap R) (N.sender t)) ∧
    ∀ j, Pi.single j 1 ∈ N.knowledge Prod.fst ((List.range T).flatMap R) (N.snk j.1)

noncomputable def roundCapacity (F : Type*) [Field F] : ℝ≥0∞ :=
  ⨆ (k : ℕ) (T : ℕ) (_ : 0 < T) (_ : RoundAchievesRate N F k T), (k : ℝ≥0∞) / T

end Network

namespace Statements
/-- R0301 Separation of characteristic p from characteristic zero as in R0187 by scalar linear
  solutions over the prime field: for every prime p there are connected simple networks N_k, k ≥ 2,
  of maximum degree at most three, with unit edge capacities shared by both directions,
  multiple-unicast sessions between pairwise distinct leaf terminals and
  6 k log k ≤ log |V(N_k)| ≤ (186 + 48 log₂ p) k log k, that have a scalar linear solution over F_p
  and over every field of characteristic p, whose linear coding capacity over every field of
  characteristic p is 1, and whose linear coding capacity over every field of characteristic zero
  and fractional multicommodity flow rate are at most (3 + 1152/k)/(k + 3) -/
def ScalarSeparationDegreeThree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ N : ℕ → B0073.Network, ∀ k, 2 ≤ k →
    (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
    (N k).HasLeafTerminals ∧
    (∀ v, (Finset.univ.filter fun e =>
      ((N k).ends e).1 = v ∨ ((N k).ends e).2 = v).card ≤ 3) ∧
    6 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
    Real.log (Fintype.card (N k).V) ≤
      (186 + 48 * (Real.log p / Real.log 2)) * (k * Real.log k) ∧
    (N k).AchievesRate (ZMod p) 1 1 ∧
    (∀ (K : Type u) [Field K] [CharP K p],
      (N k).linearCodingCapacity K = 1 ∧ (N k).AchievesRate K 1 1) ∧
    (∀ (K : Type u) [Field K] [CharZero K],
      (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3))) ∧
    (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3))

/-- R0302 Vector linear network codes become scalar linear solutions on networks of maximum degree
  three: for every undirected multiple-unicast network N with unit edge capacities shared by both
  directions and no loops and all k, n ≥ 1 there is a simple undirected network X of maximum degree
  at most three with unit edge capacities, k|S(N)| sessions between pairwise distinct leaf
  terminals and at most 11(|V(N)| + n|E(N)| + 2k|S(N)|)^4 vertices, connected if N is connected and
  has a session, with at least |V(N)| vertices if every vertex of N lies on an edge, such that over
  every field a linear code on N delivering k symbols per session with at most n uses of every edge
  gives a scalar linear solution of X, and k times the linear coding capacity of X over every field
  and k times its fractional multicommodity flow rate are at most n times those of N -/
def ScalarRealization : Prop :=
  ∀ (N : B0073.Network) (k n : ℕ), 0 < k → 0 < n → (∀ e, N.cap e = 1) →
    (∀ e, (N.ends e).1 ≠ (N.ends e).2) →
    ∃ X : B0073.Network, X.IsSimple ∧ (∀ e, X.cap e = 1) ∧ X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      Fintype.card X.S = k * Fintype.card N.S ∧
      Fintype.card X.V ≤
        11 * (Fintype.card N.V + n * Fintype.card N.E + 2 * k * Fintype.card N.S) ^ 4 ∧
      ((∀ v, ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v) → Fintype.card N.V ≤ Fintype.card X.V) ∧
      (N.underlyingGraph.Connected → Nonempty N.S → X.underlyingGraph.Connected) ∧
      (∀ (K : Type u) [Field K], N.AchievesRate K k n → X.AchievesRate K 1 1) ∧
      (∀ (K : Type u) [Field K],
        (k : ℝ≥0∞) * X.linearCodingCapacity K ≤ n * N.linearCodingCapacity K) ∧
      (k : ℝ≥0∞) * X.fractionalFlowRate ≤ n * N.fractionalFlowRate

/-- R0303 Separation of the first n prime characteristics from characteristic zero as in R0178 by
  one network of maximum degree three with scalar linear solutions: for every n ≥ 1 there is a
  simple undirected network of maximum degree at most three with unit edge capacities shared by
  both directions and multiple-unicast sessions between pairwise distinct leaf terminals that has a
  scalar linear solution and linear coding capacity 1 over every field whose characteristic is one
  of the first n primes, and whose linear coding capacity over every field of characteristic zero
  and fractional multicommodity flow rate are at most 2^(−n) -/
def FirstPrimesScalarDegreeThree : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ N : B0073.Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).card ≤ 3) ∧
    N.fractionalFlowRate ≤ (2 ^ n)⁻¹ ∧
    ∀ (K : Type u) [Field K],
      ((∃ i < n, CharP K (Nat.nth Nat.Prime i)) →
        N.linearCodingCapacity K = 1 ∧ N.AchievesRate K 1 1) ∧
      (CharZero K → N.linearCodingCapacity K ≤ (2 ^ n)⁻¹)

/-- R0304 Round codes and linear codes with a total load per edge have the same capacity, and round
  codes need not attain it: for every undirected multiple-unicast network with edge capacities
  shared by both directions and every field, the supremum of k/T over round codes with T ≥ 1 rounds
  delivering k symbols per session equals the linear coding capacity, where in each round every
  edge carries at most its capacity in both directions together and every transmission is a linear
  combination of the sender's messages and of what it received in earlier rounds; and there is a
  network with unit edge capacities and one session that has a scalar linear solution and linear
  coding capacity 1 over every field, while every round code with T ≥ 1 rounds delivers fewer than
  T symbols -/
def RoundCapacity : Prop :=
  (∀ (N : B0073.Network) (F : Type u) [Field F],
    Network.roundCapacity N F = N.linearCodingCapacity F) ∧
  ∃ N : B0073.Network, (∀ e, N.cap e = 1) ∧ Fintype.card N.S = 1 ∧ ∀ (F : Type u) [Field F],
    N.linearCodingCapacity F = 1 ∧ N.AchievesRate F 1 1 ∧
      ∀ k T, 0 < T → Network.RoundAchievesRate N F k T → k < T

/-- R0305 Separation of characteristic p from characteristic zero as in R0157 with ratio
  (1/12 − o(1)) log |V| / log log |V|: for every prime p there are connected simple networks N_k,
  k ≥ 2, with unit edge capacities shared by both directions, multiple-unicast sessions between
  pairwise distinct leaf terminals, log |V(N_k)| ≥ 4 k log k and log |V(N_k)| = (4 + o(1)) k log k,
  whose linear coding capacity over every field of characteristic p is 1 and is attained, and whose
  linear coding capacity over every field of characteristic zero and fractional multicommodity flow
  rate are at most B_k = (3 + 88/ln k)/(k + 3), where B_k log |V(N_k)| / log log |V(N_k)| → 12 -/
def SeparationLogRatio : Prop :=
  ∀ p : ℕ, p.Prime → ∃ N : ℕ → B0073.Network,
    Tendsto (fun k : ℕ => Real.log (Fintype.card (N k).V) / (k * Real.log k)) atTop (𝓝 4) ∧
    Tendsto (fun k : ℕ => (3 + 88 / Real.log k) / (k + 3) *
      (Real.log (Fintype.card (N k).V) / Real.log (Real.log (Fintype.card (N k).V))))
      atTop (𝓝 12) ∧
    ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      4 * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      (∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (N k).AchievesRate K n n) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 88 / Real.log k) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 88 / Real.log k) / (k + 3))

end Statements

end B0126
