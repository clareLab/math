-- Contains code adapted from openai/math (Apache License 2.0), changed by clareLab.
import B0008.Statements.Basic
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.LinearAlgebra.SpectralBooks.GridSpectralLimit
import OAI.LinearAlgebra.SpectralBooks.CrossDistance

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction OAI.MatrixMultiplication
open Filter Set MeasureTheory Book
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

def spectralOfEquiv {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ ι)) :
    SpectralPlacementPrices K (EuclideanSpace ℝ ι') :=
  H.pullback (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.isometry

theorem euclideanSpectral_card {n : ℕ} {ι : Type} [Fintype ι] (h : EuclideanSpectral K n)
    (hι : Fintype.card ι = n) : Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ ι)) := by
  obtain ⟨H⟩ := h
  exact ⟨spectralOfEquiv (Fintype.equivOfCardEq (by simp [hι])) H⟩

theorem euclideanSpectral_option {n : ℕ} (h : EuclideanSpectral K (n + 1)) :
    Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Option (Fin n)))) :=
  euclideanSpectral_card h (by simp)

theorem euclideanSpectral_unit (h : EuclideanSpectral K 2) :
    Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit))) :=
  euclideanSpectral_card h (by simp)

theorem realizable_of_points {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {n : ℕ} {D : Fin n → Fin n → ℝ} (x : Fin n → Y) (h : ∀ i j, dist (x i) (x j) = D i j) :
    SpectralRealizable K D :=
  ⟨Y, inferInstance, P, x, h⟩

theorem spectralCubeCharts_of_hyp {ι : Type} [Fintype ι] [Nonempty ι]
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ ι)) (hCN : GeodesicSpectralCATZero K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (hY : CATZero Y),
      Q.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι Q) :=
  exists_spectralCubeCharts_of_midpointExtensions H
    SpectralPlacementPrices.exists_finite_midpoint_extension hCN
    (fun P hY => P.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K))

theorem spectralCubeCharts_of_euclidean {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (h : EuclideanSpectral K n) (hι : Fintype.card ι = n) (hCN : GeodesicSpectralCATZero K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (hY : CATZero Y),
      Q.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι Q) := by
  obtain ⟨H⟩ := euclideanSpectral_card h hι
  exact spectralCubeCharts_of_hyp H hCN

theorem bookPrices_of_hyp {n : ℕ} (h : EuclideanSpectral K (n + 1))
    (hCN : GeodesicSpectralCATZero K) :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨H⟩ := euclideanSpectral_option h
  exact exists_book_prices_of_flat H hCN

theorem planarBookPrices_of_hyp (h : EuclideanSpectral K 2) (hCN : GeodesicSpectralCATZero K) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨H⟩ := euclideanSpectral_unit h
  exact exists_planarBook_prices_of_plane H hCN

theorem cross_distance_of_charts {X ι : Type} [MetricSpace X] [Fintype ι] [DecidableEq ι]
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : EuclideanSpace ℝ ι → X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners ι 2).image b ∪
      (coordinateCubeCorners ι 2).image c) = 3 * innerCubeWidth ι)
    (i : ι) {p q : EuclideanSpace ℝ ι} (hp : p ∈ upperUnitCubeFacet i)
    (hq : q ∈ upperUnitCubeFacet i) {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (b (p + r • EuclideanSpace.single i 1)) (c (q + s • EuclideanSpace.single i 1)) ^ 2 =
      dist p q ^ 2 + (r + s) ^ 2 := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let v₀ : LiftSphere (EuclideanSpace ℝ ι) :=
    ⟨horizontal e, mem_sphere_zero_iff_norm.mpr (by simp [e, horizontal])⟩
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hcmp (p : EuclideanSpace ℝ ι) (hp : p ∈ upperUnitCubeFacet i)
      (_ : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) i
        (fun w => dist (c w) (b (p + r • EuclideanSpace.single i 1))) :=
    spectral_facetOutwardComparison (z := p + r • e) P hX hjoint b c i v₀ hb hc hbc hboth ω
      (Ultrafilter.of_le atTop) t ht tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  exact doubled_cube_cross_distance (widthSphereMeasure v₀) (isCAT0_of_catZero hX) hb hc hbc
    hcmp hp hq hr hs

theorem cross_distance_axis {X ι : Type} [MetricSpace X] [Fintype ι] [DecidableEq ι]
    {Q : SpectralPlacementPrices K X} (hX : CATZero X) (hjoint : Q.JointlyConvexDiagonal hX)
    (C : SpectralCubeCharts ι Q) (i : ι) (k : Bool) {p q : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (C.chart k (p + r • EuclideanSpace.single i 1))
      (C.chart (!k) (q + s • EuclideanSpace.single i 1)) ^ 2 = dist p q ^ 2 + (r + s) ^ 2 := by
  cases k with
  | false =>
    exact cross_distance_of_charts Q hX hjoint _ _ (C.dist_eq false) (C.dist_eq true) C.agree
      C.corner_union i hp hq hr hs
  | true =>
    refine cross_distance_of_charts Q hX hjoint _ _ (C.dist_eq true) (C.dist_eq false)
      C.agree.symm ?_ i hp hq hr hs
    rw [Finset.union_comm]
    exact C.corner_union

theorem cross_dist_axis {X ι : Type} [MetricSpace X] [Fintype ι] [DecidableEq ι]
    {Q : SpectralPlacementPrices K X} (hX : CATZero X) (hjoint : Q.JointlyConvexDiagonal hX)
    (C : SpectralCubeCharts ι Q) (i : ι) (k : Bool) {p q : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (C.chart k (p + r • EuclideanSpace.single i 1))
      (C.chart (!k) (q + s • EuclideanSpace.single i 1)) =
        Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
  rw [← cross_distance_axis hX hjoint C i k hp hq hr hs, Real.sqrt_sq dist_nonneg]

end

end B0008
