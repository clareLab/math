module

public import B0082.Statements.Main
public import B0082.Cone.Basic
public import B0082.Graph.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open scoped ENNReal

abbrev Network : Type 1 :=
  B0082.Network

namespace Network

variable (N : Network)

def terminals : Finset N.V :=
  Finset.univ.image N.src ∪ Finset.univ.image N.snk

def cutCapacity (A : Finset N.V) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => ((N.ends e).1 ∈ A ∧ (N.ends e).2 ∉ A) ∨
    ((N.ends e).1 ∉ A ∧ (N.ends e).2 ∈ A)), N.cap e

def separatedSessions (A : Finset N.V) : ℕ :=
  (Finset.univ.filter fun i => (N.src i ∈ A ∧ N.snk i ∉ A) ∨ (N.src i ∉ A ∧ N.snk i ∈ A)).card

end Network

def cayleyNetwork (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ} (h : Fin s → Q)
    (g : Q) : Network where
  V := Q
  E := Q × Fin s
  S := Q
  ends e := (e.1, e.1 * h e.2)
  cap _ := 1
  src x := x
  snk x := x * g

def translationNetwork {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q] {s : ℕ}
    (φ : FreeGroup (Fin (s + 1)) →* Q) : Network :=
  cayleyNetwork Q (fun i => φ (FreeGroup.of i.succ)) (φ (FreeGroup.of 0))

def certificateFieldSize (p : ℕ) : ℕ :=
  (p ^ Nat.clog p 5) ^ 2

def cayleyRank (p : ℕ) : ℕ :=
  (certificateFieldSize p - 1) ^ 2 - 1

open scoped NNReal in
def IsUnitConeBall {V : Type} (G : SimpleGraph V) (ℓ : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∃ π : {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} → X, Function.Surjective π ∧
    ∀ a b, dist (π a) (π b) = euclideanConeDist (metricGraphDist G fun _ _ => ℓ) a.1 b.1

namespace Statements

/-- R0309 Linear locally verifiable certificate rates lie within a logarithmic factor of routing,
  and the logarithmic order is attained: for every undirected multiple-unicast network with t
  terminals and all fields K and K′, the fractional multicommodity flow rate is at most the
  supremum of k/n, n ≥ 1, over the linear locally verifiable certificates as in R0184 over K, and
  this supremum is at most 20(⌊log₂ t⌋ + 1) times the fractional multicommodity flow rate and at
  most 20(⌊log₂ t⌋ + 1) times the same supremum over K′; and for every prime p, with q = h² for the
  least power h of p that is at least 5, and every M ≥ 4q¹⁶ there is a connected simple undirected
  network with at most M vertices, maximum degree at most q, unit edge capacities shared by both
  directions and multiple-unicast sessions between pairwise distinct leaf terminals that has a
  linear locally verifiable certificate over a field with q elements delivering one symbol per
  session with one certificate symbol per edge, while its fractional multicommodity flow rate and
  the supremum of k/n over its linear locally verifiable certificates over each field of
  characteristic zero are at most 8(q² + 1) log q / log M -/
def CertificateRateLogarithmicBounds : Prop :=
  (∀ (N : Network) (K K' : Type u) [Field K] [Field K'],
    N.fractionalFlowRate ≤ N.linearCertificateRate K ∧
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.fractionalFlowRate ∧
    N.linearCertificateRate K ≤
      ENNReal.ofReal (20 * (Nat.log 2 N.terminals.card + 1)) * N.linearCertificateRate K') ∧
  ∀ p : ℕ, p.Prime → ∀ M : ℕ, 4 * certificateFieldSize p ^ 16 ≤ M →
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, N.degree v ≤ certificateFieldSize p) ∧
      Fintype.card N.V ≤ M ∧
      N.fractionalFlowRate ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log M) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
        ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p) / Real.log M)

/-- R0310 Logarithmic certificate gap for translation unicast on Cayley graphs of finite p-groups:
  for every prime p, with q = h² for the least power h of p that is at least 5 and s = (q − 1)² − 1,
  there are surjective homomorphisms φ_j, j ≥ 0, from the free group with free basis g, h_1, …, h_s
  onto groups Q_j of p-power order, with nested kernels of trivial intersection, such that
  φ_j(h_1), …, φ_j(h_s) generate Q_j, j + 3 ≤ |Q_j| ≤ q^(32(j + 3)), and the network on the Cayley
  graph of Q_j with respect to φ_j(h_1), …, φ_j(h_s), with unit edge capacities shared by both
  directions and one unit session from x to x·φ_j(g) for every x in Q_j, is simple and connected,
  has every vertex of degree 2s and every cycle of length at least j + 3 after adding one edge
  between the two terminals of each session, and has a linear locally verifiable certificate as in
  R0184 over a field with q elements delivering one symbol per session with one certificate symbol
  per edge, while its fractional multicommodity flow rate and the supremum of k/n, n ≥ 1, over its
  linear locally verifiable certificates over each field of characteristic zero are at most
  s/(j + 2) and at most 64 s log q / log |Q_j| -/
def CayleyTranslationLogarithmicGap : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (Q : ℕ → Type) (_ : ∀ j, Group (Q j)) (_ : ∀ j, Fintype (Q j))
    (_ : ∀ j, DecidableEq (Q j)) (φ : ∀ j, FreeGroup (Fin (cayleyRank p + 1)) →* Q j),
    (∀ j, Function.Surjective (φ j)) ∧ (∀ j, ∃ e : ℕ, Fintype.card (Q j) = p ^ e) ∧
    (∀ j, (φ (j + 1)).ker ≤ (φ j).ker) ∧ (∀ w, (∀ j, φ j w = 1) → w = 1) ∧
    ∀ j, Subgroup.closure (Set.range fun i : Fin (cayleyRank p) => φ j (FreeGroup.of i.succ)) = ⊤ ∧
      j + 3 ≤ Fintype.card (Q j) ∧
      (translationNetwork (φ j)).IsSimple ∧ (translationNetwork (φ j)).underlyingGraph.Connected ∧
      (∀ v, (translationNetwork (φ j)).degree v = 2 * cayleyRank p) ∧
      (∀ (m : ℕ) (c : Fin (m + 1) → (translationNetwork (φ j)).E ⊕ (translationNetwork (φ j)).S)
        (v : Fin (m + 1) → (translationNetwork (φ j)).V),
        IsCycle (translationNetwork (φ j)).augmentedEnds c v → j + 3 ≤ m + 1) ∧
      Fintype.card (Q j) ≤ certificateFieldSize p ^ (32 * (j + 3)) ∧
      (∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = certificateFieldSize p ∧
        (translationNetwork (φ j)).CertifiesRate F 1 1) ∧
      (translationNetwork (φ j)).fractionalFlowRate ≤
        ENNReal.ofReal ((cayleyRank p : ℝ) / (j + 2)) ∧
      (∀ (K : Type u) [Field K] [CharZero K], (translationNetwork (φ j)).linearCertificateRate K ≤
        ENNReal.ofReal ((cayleyRank p : ℝ) / (j + 2))) ∧
      (translationNetwork (φ j)).fractionalFlowRate ≤ ENNReal.ofReal
        (64 * cayleyRank p * Real.log (certificateFieldSize p) / Real.log (Fintype.card (Q j))) ∧
      ∀ (K : Type u) [Field K] [CharZero K], (translationNetwork (φ j)).linearCertificateRate K ≤
        ENNReal.ofReal (64 * cayleyRank p * Real.log (certificateFieldSize p) /
          Real.log (Fintype.card (Q j)))

/-- R0311 Logarithmic separation of characteristic p from characteristic zero as in R0185 with the
  field F_q and an explicit constant: for every prime p, with q = h² for the least power h of p
  that is at least 5, and every j ≥ 0 there is a connected simple undirected network on a vertex set
  V with |V| ≥ j + 3, maximum degree at most q, unit edge capacities shared by both directions and
  multiple-unicast sessions between pairwise distinct leaf terminals that has a linear locally
  verifiable certificate as in R0184 over the field F_q delivering one symbol per session with one
  certificate symbol per edge, while its fractional multicommodity flow rate and the supremum of
  k/n, n ≥ 1, over its linear locally verifiable certificates over each field of characteristic
  zero are at most 2(q² + 1)(3 + 4 log q) / log |V| -/
def LogarithmicCertificateSeparationExplicit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∃ N : Network,
    N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, N.degree v ≤ certificateFieldSize p) ∧ j + 3 ≤ Fintype.card N.V ∧
    N.CertifiesRate (GaloisField p (2 * Nat.clog p 5)) 1 1 ∧
    N.fractionalFlowRate ≤ ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V)) ∧
    ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
      ENNReal.ofReal (2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        (3 + 4 * Real.log (certificateFieldSize p)) / Real.log (Fintype.card N.V))

/-- R0312 Logarithmic Strassen distortion of two-dimensional CAT(0) spaces as in R0186 with
  explicit constants and an explicit space: for every prime p, with q = h² for the least power h of
  p that is at least 5, and every N ≥ 4q¹², with m = ⌊log_{q⁴} ⌊N/4⌋⌋, there are a connected simple
  undirected network with at most N vertices, unit edge capacities, multiple-unicast sessions
  between pairwise distinct leaf terminals, at most (q² + 1)|S| edges for its session set S and
  every cycle of length at least m after adding one edge between the two terminals of each
  session, that has a linear locally verifiable certificate as in R0184 over a field with q
  elements delivering one symbol per session with one certificate symbol per edge, and N distinct
  points x_1, …, x_N of the closed unit ball X of the Euclidean cone over the metric graph of that
  network with all edges of length 2π/m, such that X is a compact CAT(0) space of Hausdorff
  dimension 2 that is a finite union of isometric copies of compact convex planar sets with
  nonempty interior and L ≥ log N / (6π(q² + 1) log q) whenever some d′ in the closure of the
  nonnegative combinations of Strassen metrics on {1, …, N} over arbitrary fields satisfies
  d(x_i, x_j) ≤ d′(i, j) ≤ L·d(x_i, x_j) for all i ≠ j -/
def DistortionLowerBoundExplicit : Prop :=
  ∀ p : ℕ, p.Prime → ∀ M : ℕ, 4 * certificateFieldSize p ^ 12 ≤ M →
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      Fintype.card N.V ≤ M ∧
      Fintype.card N.E ≤ (certificateFieldSize p ^ 2 + 1) * Fintype.card N.S ∧
      (∀ (n : ℕ) (c : Fin (n + 1) → N.E ⊕ N.S) (v : Fin (n + 1) → N.V),
        IsCycle N.augmentedEnds c v → Nat.log (certificateFieldSize p ^ 4) (M / 4) ≤ n + 1) ∧
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin M → X),
        IsUnitConeBall N.underlyingGraph
          (2 * Real.pi / Nat.log (certificateFieldSize p ^ 4) (M / 4)) X ∧
        IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
        IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
        ∀ d ∈ strassenMetricCone.{u} (Fin M), ∀ L : ℝ,
          (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
            Real.log M / (6 * Real.pi * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
              Real.log (certificateFieldSize p)) ≤ L

end Statements

end B0128
