module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def familyIntrinsicVolume {ι : Type*} (s : Finset ι) (y : ι → E) : ℝ :=
  √(2 * π) * ∫ g, (⨆ i : s, ⟪y i, g⟫) ∂stdGaussian E

noncomputable def supportFunction (K : Set E) (g : E) : ℝ :=
  sSup ((fun x ↦ ⟪x, g⟫) '' K)

noncomputable def bodyIntrinsicVolume (K : Set E) : ℝ :=
  √(2 * π) * ∫ g, supportFunction K g ∂stdGaussian E

noncomputable def polarVolume (K : Set E) : ℝ :=
  (volume {v : Submodule.span ℝ K | ∀ x ∈ K, ⟪x, (v : E)⟫ ≤ 1}).toReal

noncomputable def bodyDim (K : Set E) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ K)

end Space

section Hypergraph

variable {k n : ℕ}

noncomputable def edgeIntrinsicVolumeSum (W : Finset (Fin k) → ℝ)
    (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ S, W S * familyIntrinsicVolume S (x S)

noncomputable def cutDistanceSum (W : Finset (Fin k) → ℝ)
    (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)) (A : Finset (Fin k))
    (y z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ S, W S * ∑ i ∈ S, ‖x S i - if i ∈ A then y else z‖

noncomputable def weightedDegree (W : Finset (Fin k) → ℝ) (i : Fin k) : ℝ :=
  ∑ S with i ∈ S, W S

noncomputable def largeEdgeIncidence (W : Finset (Fin k) → ℝ) : ℝ :=
  ∑ S with 3 ≤ S.card, (S.card : ℝ) * W S

end Hypergraph

noncomputable def incrementConstant (d : ℕ) : ℝ :=
  ((d : ℝ) / (d + 1)) ^ (d + 1) * Gamma (((d : ℝ) + 1) / 2) / π ^ (((d : ℝ) - 1) / 2)

noncomputable def orthogonalIncrementConstant (d : ℕ) : ℝ :=
  Gamma (((d : ℝ) + 2) / 2) / (((d : ℝ) + 1) * π ^ ((d : ℝ) / 2))

noncomputable def pairMeanDistance {n : ℕ} (a x q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖q - (a + x)‖ + ‖q - (a - x)‖) / 2

namespace Statements

/-- R0292 A cut bound for first intrinsic volumes of incidence placements of weighted hypergraphs,
  which vanishes on regular hypergraphs with edges of size at least three and at least 447
  vertices: for k ≥ 2, weights W(S) ≥ 0 on the subsets S of {1, …, k}, zero on sets with fewer
  than two elements, and points x_{S,i} of ℝ^n, let H = Σ_S W(S)·V_1(conv{x_{S,i} : i ∈ S}) with
  V_1 the first intrinsic volume, U_A(y, z) = Σ_S W(S)·(Σ_{i∈S∩A} |x_{S,i} − y| +
  Σ_{i∈S∖A} |x_{S,i} − z|) for A ⊆ {1, …, k} and y, z ∈ ℝ^n, d_i = Σ_{S∋i} W(S) and
  I_3 = Σ_{|S|≥3} |S|·W(S); then some A with |A| = ⌈k/2⌉ satisfies H − U_A(y, z) ≤
  max(0, √(k/(2(k − 1)))·(Σ_i d_i²)^(1/2) − ((2 − √3)/8)·I_3)·|y − z| for all y, z; and when
  k ≥ 447, W vanishes on sets with at most two elements and all d_i are equal, some A with
  |A| = ⌈k/2⌉ satisfies H ≤ U_A(y, z) for all y, z -/
def HypergraphIncidenceBound : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ W : Finset (Fin k) → ℝ, (∀ S, 0 ≤ W S) → (∀ S, S.card < 2 → W S = 0) →
    ∀ (n : ℕ) (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)),
      ∃ A : Finset (Fin k), A.card = (k + 1) / 2 ∧ ∀ y z : EuclideanSpace ℝ (Fin n),
        edgeIntrinsicVolumeSum W x - cutDistanceSum W x A y z ≤
          max 0 (√((k : ℝ) / (2 * ((k : ℝ) - 1))) * √(∑ i, weightedDegree W i ^ 2) -
            (2 - √3) / 8 * largeEdgeIncidence W) * ‖y - z‖) ∧
  ∀ k : ℕ, 447 ≤ k → ∀ W : Finset (Fin k) → ℝ, (∀ S, 0 ≤ W S) → (∀ S, S.card ≤ 2 → W S = 0) →
    (∀ i j, weightedDegree W i = weightedDegree W j) →
    ∀ (n : ℕ) (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)),
      ∃ A : Finset (Fin k), A.card = (k + 1) / 2 ∧ ∀ y z : EuclideanSpace ℝ (Fin n),
        edgeIntrinsicVolumeSum W x ≤ cutDistanceSum W x A y z

/-- R0293 The first intrinsic volume of a convex body grows by at most C_d·|K°|·|p|^(d+1) when a
  point p is added, and C_d is the best constant: for a compact convex set K ⊆ ℝ^n containing a
  neighbourhood of the origin in its linear span L, of dimension d ≥ 1, with
  K° = {v ∈ L : ⟨x, v⟩ ≤ 1 for all x ∈ K}, |K°| its volume in L, V_1 the first intrinsic volume
  and C_d = (d/(d + 1))^(d+1)·Γ((d + 1)/2)·π^(−(d−1)/2), every p ∈ ℝ^n satisfies
  V_1(conv(K ∪ {p})) − V_1(K) ≤ C_d·|K°|·|p|^(d+1); and for every d ≥ 1 and c < C_d some such
  K ⊆ ℝ^d of dimension d and some p ∈ ℝ^d satisfy V_1(conv(K ∪ {p})) − V_1(K) > c·|K°|·|p|^(d+1) -/
def IntrinsicVolumeIncrement : Prop :=
  (∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → Convex ℝ K →
    (∃ r > 0, ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) → 1 ≤ bodyDim K →
    ∀ p : EuclideanSpace ℝ (Fin n),
      bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K ≤
        incrementConstant (bodyDim K) * polarVolume K * ‖p‖ ^ (bodyDim K + 1)) ∧
  ∀ d : ℕ, 1 ≤ d → ∀ c : ℝ, c < incrementConstant d →
    ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ Convex ℝ K ∧
      (∃ r > 0, ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) ∧ bodyDim K = d ∧
      ∃ p : EuclideanSpace ℝ (Fin d), c * polarVolume K * ‖p‖ ^ (d + 1) <
        bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K

/-- R0294 Adding a point at distance s orthogonal to a convex body raises its first intrinsic volume
  by at most C_d^⊥·|K°|·s^(d+1) and by at least (1 + (2s/r)²)^(−d/2) times this when the body
  contains the ball of radius r of its span: for a compact convex set K ⊆ ℝ^n and r > 0 such that
  K contains every v of norm less than r in the linear span L of K, of dimension d ≥ 1, with
  K° = {v ∈ L : ⟨x, v⟩ ≤ 1 for all x ∈ K}, |K°| its volume in L, V_1 the first intrinsic volume
  and C_d^⊥ = Γ((d + 2)/2)/((d + 1)·π^(d/2)), every unit vector u orthogonal to K and every s > 0
  satisfy (1 + (2s/r)²)^(−d/2)·C_d^⊥·|K°|·s^(d+1) ≤ V_1(conv(K ∪ {su})) − V_1(K) ≤
  C_d^⊥·|K°|·s^(d+1) -/
def OrthogonalIntrinsicVolumeIncrement : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → Convex ℝ K →
    ∀ r : ℝ, 0 < r → (∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) → 1 ≤ bodyDim K →
    ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → (∀ x ∈ K, ⟪x, u⟫ = 0) → ∀ s : ℝ, 0 < s →
      (1 / √(1 + (2 * s / r) ^ 2)) ^ bodyDim K *
          (orthogonalIncrementConstant (bodyDim K) * polarVolume K * s ^ (bodyDim K + 1)) ≤
        bodyIntrinsicVolume (convexHull ℝ (insert (s • u) K)) - bodyIntrinsicVolume K ∧
      bodyIntrinsicVolume (convexHull ℝ (insert (s • u) K)) - bodyIntrinsicVolume K ≤
        orthogonalIncrementConstant (bodyDim K) * polarVolume K * s ^ (bodyDim K + 1)

/-- R0295 A lower bound for the first intrinsic volume of four points a ± x, b, h by mean distances
  to a ± x: for a, x, b, h ∈ ℝ^n and λ ∈ (0, 1) with Λ = (|x|²|h − b|² − ⟨x, h − b⟩²)^(1/2) > 0,
  J = b + λ(h − b) and f(q) = (|q − (a + x)| + |q − (a − x)|)/2, the first intrinsic volume µ of
  conv{a + x, a − x, b, h} satisfies µ ≥ f(b) + f(h) − 4|J − a|³/(27·Λ·λ(1 − λ)), and
  µ ≥ f(b) + f(h) − |J − a|³/(3π·Λ·λ(1 − λ)) if J − a is orthogonal to x and to h − b -/
def FourPointIntrinsicVolume : Prop :=
  ∀ (n : ℕ) (a x b h : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t → t < 1 →
    0 < ‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2 →
    let Λ := √(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2)
    let J := b + t • (h - b)
    let μ := familyIntrinsicVolume (Finset.univ : Finset (Fin 4)) ![a + x, a - x, b, h]
    pairMeanDistance a x b + pairMeanDistance a x h - 4 * ‖J - a‖ ^ 3 / (27 * Λ * t * (1 - t)) ≤ μ ∧
      (⟪J - a, x⟫ = 0 → ⟪J - a, h - b⟫ = 0 →
        pairMeanDistance a x b + pairMeanDistance a x h -
          ‖J - a‖ ^ 3 / (3 * π * Λ * t * (1 - t)) ≤ μ)

end Statements

end B0121
