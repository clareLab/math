import B0008.Books.Limit
import B0008.Statements.Books

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction OAI.MatrixMultiplication
open Set
open scoped Classical

noncomputable section

def liftPoint {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    EuclideanSpace ℝ (Option (Fin n)) :=
  WithLp.toLp 2 fun j => Option.elim j a fun i => x i

theorem liftPoint_none {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    liftPoint x a none = a := rfl

theorem liftPoint_some {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) (i : Fin n) :
    liftPoint x a (some i) = x i := rfl

theorem dist_liftPoint {n : ℕ} (x x' : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    dist (liftPoint x a) (liftPoint x' b) ^ 2 = dist x x' ^ 2 + (a - b) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fintype.sum_option]
  simp only [liftPoint_none, liftPoint_some, Real.dist_eq, sq_abs]
  ring

theorem liftPoint_add {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    liftPoint x 1 + r • EuclideanSpace.single none 1 = liftPoint x (1 + r) := by
  ext j
  cases j <;> simp [liftPoint]

theorem liftPoint_facet {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x k ∈ Icc (-1 : ℝ) 1) :
    liftPoint x 1 ∈ upperUnitCubeFacet (none : Option (Fin n)) := by
  refine ⟨?_, rfl⟩
  intro j
  cases j with
  | none => norm_num [liftPoint_none]
  | some i =>
    rw [liftPoint_some]
    exact hx i

theorem liftPoint_cube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, x k ∈ Icc (-1 : ℝ) 1) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    liftPoint x (1 + h) ∈ coordinateCube (Option (Fin n)) 2 := by
  intro j
  cases j with
  | none =>
    rw [liftPoint_none, Set.mem_Icc]
    constructor <;> linarith [hh.1, hh.2]
  | some i =>
    rw [liftPoint_some, Set.mem_Icc]
    constructor <;> linarith [(hx i).1, (hx i).2]

theorem manyPageBooks (hA : Attachment) : ManyPageBooks := by
  intro K _ n m hE hCN
  obtain ⟨H⟩ := euclideanSpectral_option hE
  have hflat : ∀ (S : Finset (EuclideanSpace ℝ (Option (Fin n)))) (hS : S.Nonempty),
      H.diagonal S = meanWidth S hS := by
    intro S hS
    have hc := innerProductSpace_catZero (EuclideanSpace ℝ (Option (Fin n)))
    simpa using H.flatDiagonalLaw_isometry hc
      (H.jointlyConvexDiagonal_of_raw hc (SiteTensor.rawDiagonalJointConvexity K))
      isometry_id S hS
  obtain ⟨Y, _, Q, hY, hJ, χ, hdist, hagree, hcorner⟩ :=
    exists_limit_charts (k := m + 2) (by omega) hCN (fun N => exists_gridCharts hA H hflat N m)
  refine ⟨Y, inferInstance, Q, fun i h x => χ i.val (liftPoint x (1 + h)), ?_⟩
  intro i j h h' x x' hh hh' hx hx'
  beta_reduce
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [hdist _ _ (liftPoint_cube hx hh) _ (liftPoint_cube hx' hh')]
    have e : dist x x' ^ 2 + (h - h') ^ 2 =
        dist (liftPoint x (1 + h)) (liftPoint x' (1 + h')) ^ 2 := by
      rw [dist_liftPoint]
      ring
    rw [e, Real.sqrt_sq dist_nonneg]
  · simp only [hij, ↓reduceIte]
    rw [← liftPoint_add x h, ← liftPoint_add x' h']
    have hc := cross_distance_of_charts Q hY hJ (χ i.val) (χ j.val) (hdist i.val)
      (hdist j.val) (hagree i.val j.val)
      (hcorner i.val j.val (by omega) (by omega) (fun hv => hij (Fin.ext hv))) none
      (liftPoint_facet hx) (liftPoint_facet hx') hh hh'
    have e : dist x x' ^ 2 + (h + h') ^ 2 =
        dist (χ i.val (liftPoint x 1 + h • EuclideanSpace.single none 1))
          (χ j.val (liftPoint x' 1 + h' • EuclideanSpace.single none 1)) ^ 2 := by
      rw [hc, dist_liftPoint]
      ring
    rw [e, Real.sqrt_sq dist_nonneg]

end

end B0008
