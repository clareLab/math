module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section

namespace B0093

open Finset

inductive DecisionTree (Q : Type) : Type
  | leaf (y : Bool) : DecisionTree Q
  | node (q : Q) (next : Bool → DecisionTree Q) : DecisionTree Q

namespace DecisionTree

variable {Q : Type}

def eval : DecisionTree Q → (Q → Bool) → Bool
  | leaf y, _ => y
  | node q next, x => (next (x q)).eval x

def numQueries : DecisionTree Q → (Q → Bool) → ℕ
  | leaf _, _ => 0
  | node q next, x => (next (x q)).numQueries x + 1

def queried [DecidableEq Q] : DecisionTree Q → (Q → Bool) → Finset Q
  | leaf _, _ => ∅
  | node q next, x => insert q ((next (x q)).queried x)

end DecisionTree

abbrev Update (K : Type) := K × Bool

def IsDeletion {K : Type} (u : Update K) : Prop := u.2 = false

abbrev TranscriptEntry (K : Type) := Update K × Bool × Bool

abbrev MemorylessAlgorithm (K : Type) :=
  List (TranscriptEntry K) → Update K → Bool → DecisionTree (K × Bool)

abbrev ClairvoyantAlgorithm (K : Type) :=
  List (TranscriptEntry K) → Update K → Bool → List (Update K) → DecisionTree K

def deletions {K : Type} (L : List K) : List (Update K) := L.map fun i => (i, false)

section Emptiness

variable {K : Type} [DecidableEq K]

def charVec (F : Finset K) : K → Bool := fun j => decide (j ∈ F)

def applyUpdate (F : Finset K) (u : Update K) : Finset K :=
  if u.2 then insert u.1 F else F.erase u.1

def transcriptEntry (F : Finset K) (u : Update K) : TranscriptEntry K :=
  (u, decide (u.1 ∈ F), decide (applyUpdate F u = ∅))

def transcript : Finset K → List (Update K) → List (TranscriptEntry K)
  | _, [] => []
  | F, u :: us => transcriptEntry F u :: transcript (applyUpdate F u) us

def prePostBits (F : Finset K) (u : Update K) : K × Bool → Bool :=
  fun q => if q.2 then charVec F q.1 else charVec (applyUpdate F u) q.1

def totalQueries (O : MemorylessAlgorithm K) :
    List (TranscriptEntry K) → Finset K → List (Update K) → ℕ
  | _, _, [] => 0
  | τ, F, u :: us =>
      (O τ u (decide (u.1 ∈ F))).numQueries (prePostBits F u) +
        totalQueries O (τ ++ [transcriptEntry F u]) (applyUpdate F u) us

def ZeroError (O : MemorylessAlgorithm K) (P : Update K → Prop) (t : ℕ) : Prop :=
  ∀ (F : Finset K) (σ : List (Update K)) (u : Update K), (∀ v ∈ σ, P v) → P u → σ.length < t →
    (O (transcript F σ) u (decide (u.1 ∈ σ.foldl applyUpdate F))).eval
        (prePostBits (σ.foldl applyUpdate F) u) =
      decide (applyUpdate (σ.foldl applyUpdate F) u = ∅)

def AnswersCorrectly (C : ClairvoyantAlgorithm K) :
    List (TranscriptEntry K) → Finset K → List (Update K) → Prop
  | _, _, [] => True
  | τ, F, u :: us =>
      (C τ u (decide (u.1 ∈ F)) us).eval (charVec (applyUpdate F u)) =
          decide (applyUpdate F u = ∅) ∧
        AnswersCorrectly C (τ ++ [transcriptEntry F u]) (applyUpdate F u) us

def clairvoyantQueries (C : ClairvoyantAlgorithm K) :
    List (TranscriptEntry K) → Finset K → List (Update K) → ℕ
  | _, _, [] => 0
  | τ, F, u :: us =>
      (C τ u (decide (u.1 ∈ F)) us).numQueries (charVec (applyUpdate F u)) +
        clairvoyantQueries C (τ ++ [transcriptEntry F u]) (applyUpdate F u) us

def clairvoyantValue : Finset K → Finset K → List (Update K) → ℕ
  | _, _, [] => 0
  | U, M, u :: us =>
      if applyUpdate M u = ∅ then (U.erase u.1).card
      else clairvoyantValue (U.erase u.1) (applyUpdate M u) us

end Emptiness

def AchievesExpectedCost (K : Type) [DecidableEq K] (P : Update K → Prop) (T : ℕ) (q : ℚ) :
    Prop :=
  ∃ (A : Type) (_ : Fintype A) (O : A → MemorylessAlgorithm K) (w : A → ℚ),
    (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ (∀ a, ZeroError (O a) P T) ∧
    ∀ (F : Finset K) (σ : List (Update K)), (∀ v ∈ σ, P v) → σ.length ≤ T →
      ∑ a, w a * (totalQueries (O a) [] F σ : ℚ) ≤ q

def harmonicBound (z k : ℕ) : ℚ := (z : ℚ) * harmonic k + ((k - 1 : ℕ) : ℚ)

def minimaxValue (N T : ℕ) : ℚ :=
  (range (min T N + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    fun k => harmonicBound (N - k) k

section Index

variable {I S : Type} [DecidableEq I]

def DecidesWithComplement (d q : ℕ) (c : Finset I → S)
    (p : S → Finset I → Finset I → DecisionTree I) : Prop :=
  ∀ W : Finset I, W.card = d → ∀ E : Finset I,
    (p (c E) W (E \ W)).eval (charVec E) = decide (Disjoint E W) ∧
      (p (c E) W (E \ W)).numQueries (charVec E) ≤ q

def SeparatingSubsets (d q : ℕ) (c : Finset I → S) : Prop :=
  ∀ H W : Finset I, Disjoint H W → W.card = d →
    ∃ V ⊆ W, d - q ≤ V.card ∧ ∀ X ⊆ V, c (H ∪ X) = c H → X = ∅

def DecidesWithIndex (d q : ℕ) (c : Finset I → S) (p : S → Finset I → DecisionTree I) :
    Prop :=
  ∀ W : Finset I, W.card = d → ∀ E : Finset I,
    (p (c E) W).eval (charVec E) = decide (Disjoint E W) ∧
      (p (c E) W).numQueries (charVec E) ≤ q

def DecidesWithProbes (d q r : ℕ) (c : Finset I → S) (p : S → Finset I → DecisionTree I) :
    Prop :=
  ∀ W : Finset I, W.card = d → ∀ E : Finset I,
    (p (c E) W).eval (charVec E) = decide (Disjoint E W) ∧
      (W ∩ (p (c E) W).queried (charVec E)).card ≤ q ∧
        ((p (c E) W).queried (charVec E) \ W).card ≤ r

end Index

def hammingBallVolume (n q : ℕ) : ℕ := ∑ i ∈ range (q + 1), n.choose i

def ramseyBound (s : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | r + 1, m => (fun n => ramseyBound s r n + 1)^[s * m] 0

def iteratedRamseyBound (s : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => ramseyBound s (k + 1) (iteratedRamseyBound s k m)

namespace Statements

/-- R0216 Randomized minimax value of dynamic emptiness for memoryless algorithms: for every finite
  set K of N positions and every T ∈ ℕ, the least rational q such that some finite family of
  memoryless algorithms (an algorithm that, at each update u of a table F ⊆ K, answers whether the
  updated table is empty by a decision tree over the bits of F before and after u chosen from only
  the earlier updates, the bits they overwrote and the correct earlier answers, u and the bit it
  overwrites) with rational weights w_a ≥ 0 and Σ_a w_a = 1, each zero-error on deletions after
  every sequence of fewer than T deletions, has Σ_a w_a·(total number of queries) ≤ q on every
  initial table and every sequence of at most T deletions is
  max_{0 ≤ k ≤ min(T, N)} ((N − k)·H_k + max(k − 1, 0)), where H_k is the k-th harmonic number;
  the same holds with arbitrary updates in place of deletions in both places; and some memoryless
  algorithms O_π indexed by the permutations π of K, each zero-error on all updates after every
  update sequence, have (1/N!)·Σ_π (total number of queries of O_π) ≤
  max_{0 ≤ k ≤ min(|σ|, N)} ((N − k)·H_k + max(k − 1, 0)) on every initial table and every update
  sequence σ. -/
def MemorylessMinimax : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K],
    (∀ T : ℕ,
      IsLeast {q | AchievesExpectedCost K IsDeletion T q} (minimaxValue (Fintype.card K) T) ∧
        IsLeast {q | AchievesExpectedCost K (fun _ => True) T q}
          (minimaxValue (Fintype.card K) T)) ∧
    ∃ O : Equiv.Perm K → MemorylessAlgorithm K, (∀ π t, ZeroError (O π) (fun _ => True) t) ∧
      ∀ (F : Finset K) (σ : List (Update K)),
        (∑ π, (totalQueries (O π) [] F σ : ℚ)) / (Fintype.card (Equiv.Perm K) : ℚ) ≤
          minimaxValue (Fintype.card K) σ.length

/-- R0217 Least number of queries for dynamic emptiness with known future updates: for every finite
  set K of N positions and every update sequence σ, the least q ∈ ℕ such that some clairvoyant
  algorithm (one that at each update chooses a decision tree over the bits of the updated table from
  the earlier updates, the bits they overwrote and the correct earlier answers, the current update,
  the bit it overwrites and the remaining updates) answers correctly after every update of σ whether
  the table is empty and makes at most q queries in total, on every initial table F ⊆ K, is the
  number of positions updated neither by nor before the first update after which every updated
  position was last set to 0, and 0 if there is no such update; every clairvoyant algorithm that
  answers correctly on every initial table makes at least that many queries on the empty initial
  table; and for the deletions of the elements of a nonempty list it is N − 1. -/
def ClairvoyantOptimum : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K],
    (∀ σ : List (Update K),
      IsLeast {q : ℕ | ∃ C : ClairvoyantAlgorithm K, ∀ F,
        AnswersCorrectly C [] F σ ∧ clairvoyantQueries C [] F σ ≤ q} (clairvoyantValue univ ∅ σ) ∧
      ∀ C : ClairvoyantAlgorithm K, (∀ F, AnswersCorrectly C [] F σ) →
        clairvoyantValue univ ∅ σ ≤ clairvoyantQueries C [] ∅ σ) ∧
    ∀ L : List K, L ≠ [] → clairvoyantValue (univ : Finset K) ∅ (deletions L) = Fintype.card K - 1

/-- R0218 Indices that decide whether E ∩ W = ∅ from E \ W with q queries: for all types I, S,
  all d, q ∈ ℕ and every map c from finite subsets of I to S, there is a map p such that for every
  W ⊆ I with |W| = d and every finite E ⊆ I the decision tree p(c(E), W, E \ W) over the bits of
  E answers whether E ∩ W = ∅ after at most q queries, if and only if for all disjoint finite
  H, W ⊆ I with |W| = d there is V ⊆ W with |V| ≥ max(d − q, 0) such that c(H ∪ X) ≠ c(H) for
  every nonempty X ⊆ V. -/
def ComplementCharacterisation : Prop :=
  ∀ (I S : Type) [DecidableEq I] (d q : ℕ) (c : Finset I → S),
    (∃ p, DecidesWithComplement d q c p) ↔ SeparatingSubsets d q c

/-- R0219 Least number of index values for deciding whether E ∩ W = ∅ from E \ W with q queries:
  for every finite set I and all d, q ∈ ℕ, writing δ = max(d − q, 0),
  b_s(0, m) = m, b_s(k + 1, m) = r_s(k + 1, b_s(k, m)), r_s(0, m) = m and r_s(j + 1, m) for the
  (s·m)-fold iterate of n ↦ r_s(j, n) + 1 at 0, if |I| ≥ b_{δ+1}(δ, δ + d), then the least k such
  that some maps c from subsets of I to a set of k elements and p decide whether E ∩ W = ∅ from
  c(E), W and E \ W with at most q queries to the bits of E for all E, W ⊆ I with |W| = d is
  δ + 1; and for every finite set S with δ + 1 elements, all such c with values in S and p, and
  every n ∈ ℕ, if q ≤ d and |I| ≥ b_{δ+1}(n + δ + 1, n + δ + d), then there are U ⊆ I with
  |U| = n + δ + d and f : ℕ → S such that c(A) = f(|A|) for all A ⊆ U with |A| ≤ n + δ + 1, for
  every i ≤ n the map j ↦ f(i + j) is a bijection from {0, …, δ} onto S and f(i + δ + 1) = f(i),
  and for all disjoint H, W ⊆ U with |H| ≤ n and |W| = d the decision tree p(c(H), W, H) makes
  exactly q queries on the bits of H. -/
def MinimumIndexSize : Prop :=
  (∀ (I : Type) [DecidableEq I] [Fintype I] (d q : ℕ),
    iteratedRamseyBound (d - q + 1) (d - q) (d - q + d) ≤ Fintype.card I →
    IsLeast {k | ∃ (c : Finset I → Fin k) (p : Fin k → Finset I → Finset I → DecisionTree I),
      DecidesWithComplement d q c p} (d - q + 1)) ∧
  ∀ (I S : Type) [DecidableEq I] [Fintype I] [Fintype S] (d q n : ℕ) (c : Finset I → S)
    (p : S → Finset I → Finset I → DecisionTree I),
    DecidesWithComplement d q c p → Fintype.card S = d - q + 1 → q ≤ d →
    iteratedRamseyBound (d - q + 1) (n + (d - q + 1)) (n + (d - q) + d) ≤ Fintype.card I →
    ∃ (U : Finset I) (f : ℕ → S), U.card = n + (d - q) + d ∧
      (∀ A ⊆ U, A.card ≤ n + (d - q + 1) → c A = f A.card) ∧
      (∀ i ≤ n, Function.Bijective (fun j : Fin (d - q + 1) => f (i + j.val)) ∧
        f (i + (d - q + 1)) = f i) ∧
      ∀ H ⊆ U, H.card ≤ n → ∀ W ⊆ U, Disjoint H W → W.card = d →
        (p (c H) W H).numQueries (charVec H) = q

/-- R0220 Number of index values for deciding whether E ∩ W = ∅ with q queries: for all finite
  sets I, S, all d, q ∈ ℕ and all maps c from subsets of I to S and p such that for every W ⊆ I
  with |W| = d and every E ⊆ I the decision tree p(c(E), W) over the bits of E answers whether
  E ∩ W = ∅ after at most q queries, Σ_{i ≤ dt} C(|U|, i) ≤ |S|·Σ_{i ≤ qt} C(|U|, i) for all
  disjoint D, U ⊆ I with |D| ≥ d and every t ∈ ℕ, and 2^(max(d − q, 0)·t) ≤ |S| for every t ∈ ℕ
  with d + 3dt ≤ |I|. -/
def IndexSizeWithoutComplement : Prop :=
  ∀ (I S : Type) [DecidableEq I] [Fintype I] [Fintype S] (d q : ℕ) (c : Finset I → S)
    (p : S → Finset I → DecisionTree I), DecidesWithIndex d q c p →
    (∀ D U : Finset I, d ≤ D.card → Disjoint U D → ∀ t,
      hammingBallVolume U.card (d * t) ≤ Fintype.card S * hammingBallVolume U.card (q * t)) ∧
    ∀ t, d + 3 * (d * t) ≤ Fintype.card I → 2 ^ ((d - q) * t) ≤ Fintype.card S

/-- R0221 Number of index values for deciding whether E ∩ W = ∅ with limited queries inside and
  outside W: for every finite set I, (i) for every finite set S, all d, q, r ∈ ℕ with q < d and
  all maps c from subsets of I to S and p such that for every W ⊆ I with |W| = d and every E ⊆ I
  the decision tree p(c(E), W) over the bits of E answers whether E ∩ W = ∅ querying at most q
  distinct elements of W and at most r distinct elements outside W, (2^d)^t ≤ |S|·(2^d − 1)^t for
  every t ∈ ℕ with t(d + r) ≤ |I| + r, and if |S| ≤ 2 then for every W ⊆ I with |W| = d the tree
  p(c(∅), W) queries at least |I| − d distinct elements on the bits of ∅; (ii) for all d, b, r ∈ ℕ
  with d ≥ 1 and |I| ≤ b(r + 1) there are such c and p with S = {0, 1}^b and q = d − 1 that make
  at most d − 1 + r queries; (iii) for all b, r ∈ ℕ there are such c and p with S = {0, 1}^b,
  d = 1 and q = 0 if and only if |I| ≤ b(r + 1). -/
def ProbeLimitedIndexSize : Prop :=
  ∀ (I : Type) [DecidableEq I] [Fintype I],
    (∀ (S : Type) [Fintype S] (d q r : ℕ) (c : Finset I → S) (p : S → Finset I → DecisionTree I),
      DecidesWithProbes d q r c p → q < d →
        (∀ t, t * (d + r) ≤ Fintype.card I + r → (2 ^ d) ^ t ≤ Fintype.card S * (2 ^ d - 1) ^ t) ∧
        (Fintype.card S ≤ 2 → ∀ W : Finset I, W.card = d →
          Fintype.card I ≤ ((p (c ∅) W).queried (charVec ∅)).card + d)) ∧
    (∀ d b r : ℕ, 0 < d → Fintype.card I ≤ b * (r + 1) →
      ∃ (c : Finset I → (Fin b → Bool)) (p : (Fin b → Bool) → Finset I → DecisionTree I),
        DecidesWithProbes d (d - 1) r c p ∧ DecidesWithIndex d (d - 1 + r) c p) ∧
    ∀ b r : ℕ, (∃ (c : Finset I → (Fin b → Bool)) (p : (Fin b → Bool) → Finset I → DecisionTree I),
      DecidesWithProbes 1 0 r c p) ↔ Fintype.card I ≤ b * (r + 1)

end Statements

end B0093
