module

public import B0073.Statements.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

universe u

namespace B0082

open B0073
open scoped ENNReal

abbrev Network : Type 1 :=
  B0073.Network

namespace Network

variable (N : Network)

def degree (v : N.V) : ℕ :=
  (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).card

def Slot (n : ℕ) : Type :=
  Σ e : N.E, Fin (N.cap e * n)

def View (k n : ℕ) (v : N.V) : Type :=
  {s : N.Slot n // (N.ends s.1).1 = v ∨ (N.ends s.1).2 = v} ⊕
    ({j : N.S × Fin k // N.src j.1 = v} ⊕ {j : N.S × Fin k // N.snk j.1 = v})

def view {F : Type*} {k n : ℕ} (v : N.V) (x : N.Slot n → F) (a c : N.S × Fin k → F) :
    N.View k n v → F
  | .inl s => x s.1
  | .inr (.inl j) => a j.1
  | .inr (.inr j) => c j.1

structure LinearCertificate (F : Type*) [Field F] (k n : ℕ) where
  check : (v : N.V) → Submodule F (N.View k n v → F)
  complete : ∀ a : N.S × Fin k → F, ∃ x : N.Slot n → F, ∀ v, N.view v x a a ∈ check v
  sound : ∀ (x : N.Slot n → F) (a c : N.S × Fin k → F),
    (∀ v, N.view v x a c ∈ check v) → c = a

def CertifiesRate (F : Type*) [Field F] (k n : ℕ) : Prop :=
  Nonempty (N.LinearCertificate F k n)

noncomputable def linearCertificateRate (F : Type*) [Field F] : ℝ≥0∞ :=
  ⨆ (k : ℕ) (n : ℕ) (_ : 0 < n) (_ : N.CertifiesRate F k n), (k : ℝ≥0∞) / n

end Network

structure Tensor (F : Type*) (ι : Type) where
  index : ι → Type
  [fintype : ∀ i, Fintype (index i)]
  [decEq : ∀ i, DecidableEq (index i)]
  entry : ((i : ι) → index i) → F

attribute [instance] Tensor.fintype Tensor.decEq

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

def IsRestriction (S T : Tensor F ι) : Prop :=
  ∃ A : (i : ι) → S.index i → T.index i → F, ∀ b : (i : ι) → S.index i,
    S.entry b = ∑ a : (i : ι) → T.index i, (∏ i, A i (b i) (a i)) * T.entry a

def directSum (S T : Tensor F ι) : Tensor F ι where
  index i := S.index i ⊕ T.index i
  entry c :=
    if h : ∀ i, (c i).isLeft then S.entry fun i => (c i).getLeft (h i)
    else if h' : ∀ i, (c i).isRight then T.entry fun i => (c i).getRight (h' i)
    else 0

def tensorProduct (S T : Tensor F ι) : Tensor F ι where
  index i := S.index i × T.index i
  entry c := S.entry (fun i => (c i).1) * T.entry (fun i => (c i).2)

variable (F) in
def unit (n : ℕ) : Tensor F ι where
  index _ := Fin n
  entry c := if ∀ i j, c i = c j then 1 else 0

variable (F) in
def pairUnit (q : ℕ) (x y : ι) : Tensor F ι where
  index i := Fin (if i = x ∨ i = y then q else 1)
  entry c := if (c x : ℕ) = (c y : ℕ) then 1 else 0

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

structure IsSpectralPoint (φ : Tensor F ι → ℝ) : Prop where
  monotone : ∀ S T : Tensor F ι, S.IsRestriction T → φ S ≤ φ T
  additive : ∀ S T : Tensor F ι, φ (S.directSum T) = φ S + φ T
  multiplicative : ∀ S T : Tensor F ι, φ (S.tensorProduct T) = φ S * φ T
  normalized : ∀ n : ℕ, φ (Tensor.unit F n) = n

noncomputable def strassenDist (φ : Tensor F ι → ℝ) (c : ℝ) (x y : ι) : ℝ :=
  if x = y then 0 else c * Real.logb 2 (φ (Tensor.pairUnit F 2 x y))

def IsStrassenMetric (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) : Prop :=
  ∃ (F : Type u) (_ : Field F) (φ : Tensor F ι → ℝ), IsSpectralPoint φ ∧
    ∃ c : ℝ, 0 < c ∧ d = strassenDist φ c

def strassenMetricCone (ι : Type) [Fintype ι] [DecidableEq ι] : Set (ι → ι → ℝ) :=
  closure {d | ∃ (n : ℕ) (w : Fin n → ℝ) (m : Fin n → ι → ι → ℝ),
    (∀ k, 0 ≤ w k ∧ IsStrassenMetric.{u} ι (m k)) ∧ d = ∑ k, w k • m k}

def IsGeodesicPath {X : Type*} (d : X → X → ℝ) (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    d (γ s) (γ t) = |s - t| * d x y

def IsCATZero {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, ∃ γ, IsGeodesicPath d x y γ) ∧
    ∀ x y z γ η, IsGeodesicPath d x y γ → IsGeodesicPath d x z η →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        d (γ s) (η t) ^ 2 ≤ s ^ 2 * d x y ^ 2 + t ^ 2 * d x z ^ 2 -
          s * t * (d x y ^ 2 + d x z ^ 2 - d y z ^ 2)

def IsFiniteUnionOfPlanarConvexSets (X : Type*) [MetricSpace X] : Prop :=
  ∃ (n : ℕ) (K : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
    (f : Fin n → EuclideanSpace ℝ (Fin 2) → X),
    (∀ i, IsCompact (K i) ∧ Convex ℝ (K i) ∧ (interior (K i)).Nonempty ∧
      ∀ a ∈ K i, ∀ b ∈ K i, dist (f i a) (f i b) = dist a b) ∧
    ∀ x, ∃ i, ∃ a ∈ K i, f i a = x

namespace Statements

/-- R0184 Weighted girth bound for linear locally verifiable certificates in characteristic zero:
  for every undirected multiple-unicast network with session set S, every linear locally
  verifiable certificate over a field of characteristic zero that delivers k symbols per session
  with n·c(e) certificate symbols on every edge e of capacity c(e), and all positive functions l
  and γ on the edges of the multigraph obtained by adding one edge between the two terminals of
  each session such that every cycle through an edge a has l-length at least γ(a),
  k·|S| ≤ Σ_a l(a)·d(a)/γ(a), where d(a) is n·c(a) for a network edge and k for a session edge;
  here such a certificate fixes at every vertex a subspace in which the certificate symbols on
  its edges, the inputs of the sessions it is the source of and the claimed outputs of the
  sessions it is the sink of must lie, every input extends to an assignment accepted at every
  vertex with every claimed output equal to its input, and acceptance at every vertex forces
  every claimed output to equal its input -/
def CertificateWeightedGirthBound : Prop :=
  ∀ (N : Network) (K : Type u) [Field K] [CharZero K] (k n : ℕ), N.CertifiesRate K k n →
    ∀ l γ : N.E ⊕ N.S → ℝ, (∀ a, 0 < l a) → (∀ a, 0 < γ a) →
      (∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
        IsCycle N.augmentedEnds c v → ∀ i, γ (c i) ≤ ∑ j, l (c j)) →
      (k : ℝ) * Fintype.card N.S ≤ ∑ e, l (.inl e) * ((N.cap e : ℝ) * n) / γ (.inl e) +
        ∑ i, l (.inr i) * k / γ (.inr i)

/-- R0185 Logarithmic separation of characteristic p from characteristic zero for linear locally
  verifiable certificates in bounded-degree undirected networks: for every prime p there are C
  and connected simple undirected networks N_j, j ≥ 0, with at least j + 3 vertices, maximum
  degree at most h², where h is the least power of p that is at least 5, unit edge capacities
  shared by both directions and multiple-unicast sessions between pairwise distinct leaf
  terminals, that have a linear locally verifiable certificate as in R0184 over a finite field of
  characteristic p delivering one symbol per session with one certificate symbol per edge, while
  their fractional multicommodity flow rate and the supremum of k/n, n ≥ 1, over their linear
  locally verifiable certificates over each field of characteristic zero are at most
  C / log |V(N_j)| -/
def LogarithmicCertificateSeparation : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (C : ℝ) (N : ℕ → Network), ∀ j,
    (N j).IsSimple ∧ (N j).underlyingGraph.Connected ∧ (∀ e, (N j).cap e = 1) ∧
    (N j).HasLeafTerminals ∧ (∀ v, (N j).degree v ≤ (p ^ Nat.clog p 5) ^ 2) ∧
    j + 3 ≤ Fintype.card (N j).V ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p), (N j).CertifiesRate F 1 1) ∧
    (N j).fractionalFlowRate ≤ ENNReal.ofReal (C / Real.log (Fintype.card (N j).V)) ∧
    ∀ (K : Type u) [Field K] [CharZero K],
      (N j).linearCertificateRate K ≤ ENNReal.ofReal (C / Real.log (Fintype.card (N j).V))

/-- R0186 Logarithmic Strassen distortion of two-dimensional CAT(0) spaces: there are c₀ > 0 and N₀
  such that for every N ≥ N₀ there are a compact CAT(0) space X of Hausdorff dimension 2 that is a
  finite union of isometric copies of compact convex planar sets with nonempty interior and N
  distinct points x_1, …, x_N of X such that L ≥ c₀ log N whenever some d′ in the closure of the
  nonnegative combinations of Strassen metrics on {1, …, N} over arbitrary fields satisfies
  d(x_i, x_j) ≤ d′(i, j) ≤ L·d(x_i, x_j) for all i ≠ j -/
def DistortionLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (x : Fin N → X),
    IsCATZero (dist : X → X → ℝ) ∧ dimH (Set.univ : Set X) = 2 ∧
    IsFiniteUnionOfPlanarConvexSets X ∧ Function.Injective x ∧
    ∀ d ∈ strassenMetricCone.{u} (Fin N), ∀ L : ℝ,
      (∀ i j, i ≠ j → dist (x i) (x j) ≤ d i j ∧ d i j ≤ L * dist (x i) (x j)) →
        c₀ * Real.log N ≤ L

end Statements

end B0082
