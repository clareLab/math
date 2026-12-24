module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

def IsClosedConvexCone {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def gaussianMass (K : Set E) : ℝ :=
  (stdGaussian E K).toReal

noncomputable def gaussianFirstMoment (K : Set E) : E :=
  ∫ x in K, x ∂stdGaussian E

noncomputable def medianValue {k : ℕ} (w : Fin k → ℝ) (x : Fin k → E) : ℝ :=
  ⨅ z : E, ∑ i, w i * ‖x i - z‖

noncomputable def firstIntrinsicVolume {k : ℕ} (x : Fin k → E) : ℝ :=
  √(2 * π) * ∫ g, (⨆ i, ⟪x i, g⟫) ∂stdGaussian E

end Space

def planarSector (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | |x ⟨1, by omega⟩| * cos θ ≤ x ⟨0, by omega⟩ * sin θ}

noncomputable def orderedBlockValue (a b c : ℝ) : ℝ :=
  if b ^ 2 + c ^ 2 ≤ a ^ 2 then min a (b + c)
  else 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))

noncomputable def blockValue {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) : ℝ :=
  let s : Fin 3 → ℝ := fun j ↦ ∑ i with β i = j, w i
  let a := max (s 0) (max (s 1) (s 2))
  let c := min (s 0) (min (s 1) (s 2))
  orderedBlockValue a (s 0 + s 1 + s 2 - a - c) c

noncomputable def bestBlockValue {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (blockValue w)

def oddSplit (m : ℕ) (i : Fin (2 * m + 1)) : Fin 3 :=
  if (i : ℕ) < m then 0 else if (i : ℕ) < 2 * m then 1 else 2

namespace Statements

/-- R0107 The Gaussian first moment of a closed convex cone of Gaussian measure p has length at
  least sin(πp)/√(2π), with equality for planar cones: for every d ≥ 1 and closed convex cone K ⊆
  ℝ^d, with G standard Gaussian in ℝ^d, p = P(G ∈ K) and b = E[G·1_K(G)], |b| ≥ sin(πp)/√(2π); for d
  ≥ 2 and p in (0, 1/2], K = S × ℝ^(d−2) with S = {(r cos φ, r sin φ) : r ≥ 0, |φ| ≤ πp} has P(G ∈
  K) = p and |b| = sin(πp)/√(2π) -/
def ConeFirstMoment : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsClosedConvexCone K →
      sin (π * gaussianMass K) / √(2 * π) ≤ ‖gaussianFirstMoment K‖) ∧
  ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 0 < p → p ≤ 1 / 2 →
    gaussianMass (planarSector d hd (π * p)) = p ∧
      ‖gaussianFirstMoment (planarSector d hd (π * p))‖ = sin (π * p) / √(2 * π)

/-- R0108 The minimal weighted distance sum of finitely many points is at most a three-block
  constant times the first intrinsic volume of their convex hull, and the constant is attained in
  the plane: for d, k ≥ 1, points x_1, …, x_k of ℝ^d and weights w_1, …, w_k ≥ 0, let M be the
  infimum over z in ℝ^d of Σ_i w_i·|x_i − z| and µ the first intrinsic volume of their convex hull;
  for a partition of {1, …, k} into three possibly empty blocks with weight sums a ≥ b ≥ c put V =
  min(a, b + c) if a² ≥ b² + c² and V = 2abc/√((a + b + c)(−a + b + c)(a − b + c)(a + b − c))
  otherwise, and let V* be the largest V; then M ≤ V*·µ, and for k ≥ 2 some partition with V = V*
  and some y_1, y_2, y_3 in ℝ² give µ > 0 and M = V*·µ for x_i = y_j when i is in the j-th block;
  for every m ≥ 1 and 2m + 1 unit weights, M ≤ (m²/√(m² − 1/4))·µ, with equality and µ > 0 for some
  three points of ℝ² carrying m, m and 1 -/
def MedianFirstIntrinsicVolume : Prop :=
  (∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∀ (w : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 ≤ w i) → medianValue w x ≤ bestBlockValue w * firstIntrinsicVolume x) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ w : Fin k → ℝ, (∀ i, 0 ≤ w i) →
      ∃ β : Fin k → Fin 3, blockValue w β = bestBlockValue w ∧
        ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (β i)) ∧
          medianValue w (fun i ↦ y (β i)) =
            bestBlockValue w * firstIntrinsicVolume (fun i ↦ y (β i))) ∧
  ∀ m : ℕ, 1 ≤ m →
    (∀ d : ℕ, 1 ≤ d → ∀ x : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin d),
      medianValue (fun _ ↦ 1) x ≤ (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume x) ∧
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (oddSplit m i)) ∧
      medianValue (fun _ ↦ 1) (fun i ↦ y (oddSplit m i)) =
        (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume (fun i ↦ y (oddSplit m i))

end Statements

end B0049
