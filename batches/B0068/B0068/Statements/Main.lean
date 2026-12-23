module

public import B0049.Statements.Main
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

namespace B0068.Statements

open Real EuclideanGeometry B0049

open Classical in
/-- R0144 Equality in the bound M ≤ V*·μ of R0108 holds exactly for two points whose smaller weight
  is V* and for triangles weighted by V* times the cosines of their half angles, with the points of
  weight zero in their convex hull: for all d, k, points x_1, …, x_k of ℝ^d and weights w_1, …, w_k
  ≥ 0, with M, μ and V* as in R0108, Y the set of the x_i with w_i > 0 and ω(y) the sum of the w_i
  with x_i = y, if V* > 0 and μ > 0, then M = V*·μ if and only if every x_i lies in the convex hull
  of Y and either Y = {y_1, y_2} with min(ω(y_1), ω(y_2)) = V*, or Y = {y_1, y_2, y_3} with y_1,
  y_2, y_3 affinely independent and ω(y_j) = V*·cos(α_j/2) for j = 1, 2, 3, where α_j is the angle
  of the triangle y_1y_2y_3 at y_j -/
def MedianEquality : Prop :=
  ∀ (d k : ℕ) (w : Fin k → ℝ) (x : Fin k → EuclideanSpace ℝ (Fin d)), (∀ i, 0 ≤ w i) →
    0 < bestBlockValue w → 0 < firstIntrinsicVolume x →
    (medianValue w x = bestBlockValue w * firstIntrinsicVolume x ↔
      (∀ i, x i ∈ convexHull ℝ (x '' {i | 0 < w i})) ∧
        ((∃ y₁ y₂, x '' {i | 0 < w i} = {y₁, y₂} ∧
            min (∑ i with x i = y₁, w i) (∑ i with x i = y₂, w i) = bestBlockValue w) ∨
          ∃ y : Fin 3 → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ y ∧
            x '' {i | 0 < w i} = Set.range y ∧
            ∀ j, ∑ i with x i = y j, w i =
              bestBlockValue w * cos (∠ (y (j + 1)) (y j) (y (j + 2)) / 2)))

open Classical in
/-- R0145 For 2m + 1 unit weights, equality in the bound of R0108 holds exactly for triangles
  carrying m, m and 1 of the points whose angles α at the two vertices carrying m satisfy sin(α/2) =
  1/(2m): for all m ≥ 1, d and points x_1, …, x_{2m+1} of ℝ^d, with M and μ as in R0108 for unit
  weights, if μ > 0, then M = (m²/√(m² − 1/4))·μ if and only if there are affinely independent y_1,
  y_2, y_3 in ℝ^d with x_i = y_1 for exactly m indices i, x_i = y_2 for exactly m and x_i = y_3 for
  exactly one, such that the angles α_1, α_2 of the triangle y_1y_2y_3 at y_1 and y_2 satisfy
  sin(α_1/2) = sin(α_2/2) = 1/(2m) -/
def OddMedianEquality : Prop :=
  ∀ m d : ℕ, 1 ≤ m → ∀ x : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin d),
    0 < firstIntrinsicVolume x →
    (medianValue (fun _ ↦ 1) x = (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume x ↔
      ∃ y : Fin 3 → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ y ∧
        (Finset.univ.filter fun i ↦ x i = y 0).card = m ∧
        (Finset.univ.filter fun i ↦ x i = y 1).card = m ∧
        (Finset.univ.filter fun i ↦ x i = y 2).card = 1 ∧
        sin (∠ (y 1) (y 0) (y 2) / 2) = 1 / (2 * m) ∧
        sin (∠ (y 0) (y 1) (y 2) / 2) = 1 / (2 * m))

end B0068.Statements
