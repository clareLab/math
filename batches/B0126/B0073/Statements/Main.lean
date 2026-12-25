module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

universe u

namespace B0073

open Filter Topology
open scoped ENNReal

structure Network where
  V : Type
  E : Type
  S : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [fintypeS : Fintype S]
  [decEqV : DecidableEq V]
  [decEqE : DecidableEq E]
  [decEqS : DecidableEq S]
  ends : E → V × V
  cap : E → ℕ
  src : S → V
  snk : S → V

attribute [instance] Network.fintypeV Network.fintypeE Network.fintypeS Network.decEqV
  Network.decEqE Network.decEqS

structure Network.Transmission (N : Network) (F J : Type*) where
  edge : N.E
  forward : Bool
  codingVector : J → F

namespace Network

variable (N : Network) {F J : Type*}

def sender (t : N.Transmission F J) : N.V :=
  if t.forward then (N.ends t.edge).1 else (N.ends t.edge).2

def receiver (t : N.Transmission F J) : N.V :=
  if t.forward then (N.ends t.edge).2 else (N.ends t.edge).1

def knowledge [Field F] [DecidableEq J] (owner : J → N.S) (l : List (N.Transmission F J))
    (v : N.V) : Submodule F (J → F) :=
  Submodule.span F ({x | ∃ j, N.src (owner j) = v ∧ x = Pi.single j 1} ∪
    {x | ∃ t ∈ l, N.receiver t = v ∧ x = t.codingVector})

def IsLinearCode [Field F] [DecidableEq J] (owner : J → N.S) (C : List (N.Transmission F J)) :
    Prop :=
  (∀ l₁ t l₂, C = l₁ ++ t :: l₂ → t.codingVector ∈ N.knowledge owner l₁ (N.sender t)) ∧
    ∀ j, Pi.single j 1 ∈ N.knowledge owner C (N.snk (owner j))

def load (C : List (N.Transmission F J)) (e : N.E) : ℕ :=
  C.countP fun t => t.edge = e

def augmentedEnds : N.E ⊕ N.S → N.V × N.V
  | .inl e => N.ends e
  | .inr i => (N.src i, N.snk i)

def AchievesRate (F : Type*) [Field F] (k n : ℕ) : Prop :=
  ∃ C : List (N.Transmission F (N.S × Fin k)), N.IsLinearCode Prod.fst C ∧
    ∀ e, N.load C e ≤ N.cap e * n

noncomputable def linearCodingCapacity (F : Type*) [Field F] : ℝ≥0∞ :=
  ⨆ (k : ℕ) (n : ℕ) (_ : 0 < n) (_ : N.AchievesRate F k n), (k : ℝ≥0∞) / n

def IsSimple : Prop :=
  (∀ e, (N.ends e).1 ≠ (N.ends e).2) ∧
    ∀ e f, N.ends e = N.ends f ∨ N.ends e = (N.ends f).swap → e = f

def underlyingGraph : SimpleGraph N.V :=
  SimpleGraph.fromRel fun u v => ∃ e, N.ends e = (u, v)

def IsLeaf (v : N.V) : Prop :=
  (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).card = 1

def HasLeafTerminals : Prop :=
  Function.Injective N.src ∧ Function.Injective N.snk ∧ (∀ i j, N.src i ≠ N.snk j) ∧
    ∀ i, N.IsLeaf (N.src i) ∧ N.IsLeaf (N.snk i)

def netOutflow (f : N.E → Bool → ℝ) (v : N.V) : ℝ :=
  ∑ e, (f e true - f e false) *
    ((if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0))

def IsMulticommodityFlow (r : ℝ) (f : N.S → N.E → Bool → ℝ) : Prop :=
  (∀ i e b, 0 ≤ f i e b) ∧ (∀ e, ∑ i, (f i e true + f i e false) ≤ N.cap e) ∧
    ∀ i v, N.netOutflow (f i) v =
      (if v = N.src i then r else 0) - (if v = N.snk i then r else 0)

noncomputable def fractionalFlowRate : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : ∃ f, N.IsMulticommodityFlow r f), ENNReal.ofReal r

end Network

def IsCycle {V A : Type*} (ends : A → V × V) {n : ℕ} (c : Fin (n + 1) → A)
    (v : Fin (n + 1) → V) : Prop :=
  Function.Injective c ∧ Function.Injective v ∧
    ∀ i, ends (c i) = (v i, v (i + 1)) ∨ ends (c i) = (v (i + 1), v i)

namespace BravermanHe

def mul9 (x y : ℕ) : ℕ :=
  (x * y + 2 * (x / 3) * (y / 3)) % 3 + 3 * ((x * (y / 3) + y * (x / 3)) % 3)

def add9 (x y : ℕ) : ℕ :=
  (x + y) % 3 + 3 * ((x / 3 + y / 3) % 3)

def dot9 (x y : ℕ × ℕ × ℕ) : ℕ :=
  add9 (add9 (mul9 x.1 y.1) (mul9 x.2.1 y.2.1)) (mul9 x.2.2 y.2.2)

def points : List (ℕ × ℕ × ℕ) :=
  (0, 0, 1) :: (List.range 9).map (fun a => (0, 1, a)) ++
    (List.range 9).flatMap fun a => (List.range 9).map fun b => (1, a, b)

def incidences : List (ℕ × ℕ) :=
  (List.range 91).flatMap fun i =>
    ((List.range 91).filter fun j =>
      dot9 (points.getD i (0, 0, 0)) (points.getD j (0, 0, 0)) == 0).map fun j => (i, 91 + j)

def deleted : List ℕ :=
  [
    7, 8, 9, 30, 31, 38, 39, 56, 57, 60, 68, 75, 79, 84, 88, 94, 102, 103, 117, 122, 127, 128,
    141, 151, 154, 155, 157, 163, 164, 166, 167, 168, 176, 179, 183, 187, 203, 207, 208, 212,
    215, 221, 224, 225, 231, 234, 236, 237, 238, 242, 243, 251, 253, 266, 282, 290, 300, 309,
    318, 321, 324, 325, 330, 333, 338, 341, 349, 380, 386, 387, 389, 396, 398, 400, 401, 406,
    407, 409, 411, 412, 418, 425, 426, 428, 439, 444, 454, 458, 464, 465, 468, 470, 476, 480,
    481, 492, 502, 503, 504, 513, 517, 521, 522, 527, 539, 541, 544, 548, 552, 557, 559, 569,
    579, 583, 585, 588, 592, 593, 598, 602, 603, 606, 607, 612, 619, 620, 632, 634, 643, 646,
    670, 672, 673, 674, 682, 685, 688, 694, 695, 701, 702, 703, 709, 716, 718, 737, 746, 754,
    757, 759, 773, 790, 821, 835, 837, 838, 839, 841, 842, 843, 846, 850, 853, 856, 857, 861,
    862, 882, 884, 885, 887, 900, 901, 904, 907
  ]

def nonSessions : List ℕ :=
  [102, 103, 163, 164, 341, 349, 386, 406, 470, 476, 513, 517, 603, 606, 674, 716, 861, 862]

def topologicalOrder : List ℕ :=
  [
    93, 23, 16, 143, 107, 54, 88, 38, 157, 40, 171, 124, 123, 118, 90, 32, 15, 146, 114, 179,
    181, 39, 128, 0, 119, 83, 21, 6, 132, 160, 17, 79, 22, 42, 41, 174, 5, 167, 26, 96, 8, 61,
    168, 101, 75, 43, 102, 127, 99, 12, 30, 57, 147, 92, 138, 159, 113, 31, 172, 7, 116, 78,
    28, 126, 19, 120, 89, 117, 9, 14, 122, 56, 72, 115, 153, 47, 65, 103, 74, 137, 97, 10, 110,
    154, 135, 95, 4, 125, 86, 139, 34, 162, 80, 87, 129, 27, 134, 140, 36, 13, 148, 149, 82,
    37, 176, 91, 73, 1, 51, 141, 105, 109, 35, 44, 130, 66, 11, 98, 121, 25, 76, 169, 49, 53,
    150, 2, 104, 29, 158, 69, 180, 81, 52, 106, 112, 131, 164, 63, 71, 170, 155, 24, 64, 156,
    62, 48, 46, 145, 163, 45, 77, 175, 33, 142, 18, 178, 166, 144, 152, 55, 67, 70, 177, 85,
    111, 20, 136, 84, 100, 58, 151, 68, 50, 133, 165, 94, 60, 173, 3, 59, 161, 108
  ]

def vertex (i : ℕ) : Fin 182 :=
  ⟨i % 182, Nat.mod_lt _ (by decide)⟩

def endpoints (q : ℕ) : Fin 182 × Fin 182 :=
  let p := incidences.getD q (0, 0)
  if topologicalOrder.idxOf p.1 < topologicalOrder.idxOf p.2 then (vertex p.1, vertex p.2)
  else (vertex p.2, vertex p.1)

def network : Network where
  V := Fin 182
  E := {q : Fin 910 // q.val ∉ deleted}
  S := {q : Fin 910 // q.val ∈ deleted ∧ q.val ∉ nonSessions}
  ends q := endpoints q.val
  cap _ := 1
  src q := (endpoints q.val).1
  snk q := (endpoints q.val).2

end BravermanHe

namespace Statements

/-- R0154 Girth bound for linear network coding in characteristic zero: for every undirected
  multiple-unicast network and every linear network code over a field of characteristic zero, the
  number of field symbols carried by the edges in both directions is at least g − 1 times the number
  of message symbols delivered whenever every cycle of the multigraph obtained by adding one edge
  between the two terminals of each session has length at least g -/
def GirthBound : Prop :=
  ∀ (N : Network) (F : Type u) [Field F] [CharZero F] (J : Type) [Fintype J] [DecidableEq J]
    (owner : J → N.S) (C : List (N.Transmission F J)), N.IsLinearCode owner C →
    ∀ g : ℕ, (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ n + 1) →
    (g - 1) * Fintype.card J ≤ ∑ e, N.load C e

/-- R0155 Weighted girth bound for linear network coding in characteristic zero: for every
  undirected multiple-unicast network, every linear network code over a field of characteristic zero
  and all positive functions l and γ on the edges of the multigraph obtained by adding one edge
  between the two terminals of each session such that every cycle through an edge a has l-length at
  least γ(a), the number of message symbols delivered is at most Σ_a l(a) d(a)/γ(a), where d(a) is
  the number of field symbols carried by a in both directions for a network edge and the number of
  message symbols of the session for a session edge -/
def WeightedGirthBound : Prop :=
  ∀ (N : Network) (F : Type u) [Field F] [CharZero F] (J : Type) [Fintype J] [DecidableEq J]
    (owner : J → N.S) (C : List (N.Transmission F J)), N.IsLinearCode owner C →
    ∀ l γ : N.E ⊕ N.S → ℝ, (∀ a, 0 < l a) → (∀ a, 0 < γ a) →
      (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        IsCycle N.augmentedEnds c v → ∀ i, γ (c i) ≤ ∑ k, l (c k)) →
      (Fintype.card J : ℝ) ≤ ∑ e, l (.inl e) * N.load C e / γ (.inl e) +
        ∑ i, l (.inr i) * (Finset.univ.filter fun j => owner j = i).card / γ (.inr i)

/-- R0156 Linear coding capacity of the Braverman–He network in characteristic zero: the network of
  Braverman and He on the incidence graph of PG(2,9), which has a scalar linear solution over F_9,
  has linear coding capacity at most 147/157 over every field of characteristic zero -/
def BravermanHeCapacity : Prop :=
  BravermanHe.network.AchievesRate (GaloisField 3 2) 1 1 ∧
    ∀ (K : Type u) [Field K] [CharZero K],
      BravermanHe.network.linearCodingCapacity K ≤ 147 / 157

/-- R0157 Near-logarithmic separation of characteristic p from characteristic zero for linear coding
  in undirected networks: for every prime p there are connected simple undirected networks N_k, k ≥
  2, with unit edge capacities shared by both directions, multiple-unicast sessions between pairwise
  distinct leaf terminals and log |V(N_k)| = Θ(k log k), and a sequence ε_k → 0 such that the linear
  coding capacity of N_k over every field of characteristic p is 1 and is attained, and its linear
  coding capacity over every field of characteristic zero and its fractional multicommodity flow
  rate are at most (3 + ε_k)/(k + 3) -/
def CharacteristicSeparation : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (ε : ℕ → ℝ) (c₁ c₂ : ℝ),
    0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      c₁ * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤ c₂ * (k * Real.log k) ∧
      (∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (N k).AchievesRate K n n) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + ε k) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + ε k) / (k + 3))

end Statements

end B0073
