import B0008.Common

namespace B0008

open OAI.LinearAlgebra.SpectralBooks MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

noncomputable section

theorem vec_eta (x : EuclideanSpace ℝ (Fin 2)) : x = !₂[x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

theorem dist_vec (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem inner_vec (u : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪u, (!₂[a, b] : EuclideanSpace ℝ (Fin 2))⟫ = a * u 0 + b * u 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem vec_mem {r a b : ℝ} (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ coordinateCube (Fin 2) r := by
  show ∀ j, _
  rw [Fin.forall_fin_two]
  exact ⟨ha, hb⟩

theorem corners_subset {r : ℝ} (hr : 0 ≤ r) :
    (coordinateCubeCorners (Fin 2) r : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      coordinateCube (Fin 2) r := by
  intro x hx j
  rcases mem_coordinateCubeCorners_iff.mp hx j with h | h <;> rw [h] <;>
    constructor <;> linarith

theorem corners_eq : coordinateCubeCorners (Fin 2) 1 =
    {!₂[-1, 1], !₂[1, 1], !₂[1, -1], !₂[-1, -1]} := by
  ext x
  rw [mem_coordinateCubeCorners_iff, Fin.forall_fin_two]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩ <;> rw [vec_eta x, h0, h1] <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem max_identity (a b : ℝ) :
    max (a + 2 * b) (max (-a + b) (max (a + b) (max (a - b) (-a - b)))) + max (-a + b) (a + b) =
      max (-a + b) (max (a + b) (max (a - b) (-a - b))) +
        max (-a + b) (max (a + b) (a + 2 * b)) := by
  rcases le_total 0 b with hb | hb
  · have hM : max (-a + b) (max (a + b) (max (a - b) (-a - b))) = max (-a + b) (a + b) := by
      apply le_antisymm
      · exact max_le (le_max_left _ _) (max_le (le_max_right _ _)
          (max_le (le_max_of_le_right (by linarith)) (le_max_of_le_left (by linarith))))
      · exact max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
    have hA : max (a + 2 * b) (max (-a + b) (a + b)) =
        max (-a + b) (max (a + b) (a + 2 * b)) := by
      apply le_antisymm
      · exact max_le (le_max_of_le_right (le_max_right _ _))
          (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      · exact max_le (le_max_of_le_right (le_max_left _ _))
          (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _))
    rw [hM, hA]
    ring
  · have hA : max (a + 2 * b) (max (-a + b) (max (a + b) (max (a - b) (-a - b)))) =
        max (-a + b) (max (a + b) (max (a - b) (-a - b))) :=
      max_eq_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (by linarith))))
    rw [hA, max_eq_left (show a + 2 * b ≤ a + b by linarith)]

theorem support_insert_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (v w : E) (T : Finset E) (u : E) :
    support (insert v (insert w T)) (Finset.insert_nonempty _ _) u =
      max ⟪u, v⟫ (support (insert w T) (Finset.insert_nonempty _ _) u) := by
  unfold support
  exact Finset.sup'_insert (Finset.insert_nonempty _ _) _

theorem support_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (v w : E) (u : E) :
    support {v, w} (Finset.insert_nonempty _ _) u = max ⟪u, v⟫ ⟪u, w⟫ := by
  unfold support
  exact Finset.sup'_insert (Finset.singleton_nonempty _) _

theorem support_pentagon_of {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty)
    (h : S = {!₂[-1, 1], !₂[1, 1], !₂[1, -1], !₂[-1, -1]}) (u : EuclideanSpace ℝ (Fin 2)) :
    support (insert !₂[1, 2] S) (Finset.insert_nonempty _ _) u +
        support {!₂[-1, 1], !₂[1, 1]} (Finset.insert_nonempty _ _) u =
      support S hS u + support {!₂[-1, 1], !₂[1, 1], !₂[1, 2]} (Finset.insert_nonempty _ _) u := by
  subst h
  simp only [support_insert_two, support_pair]
  have e1 : ⟪u, (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))⟫ = -u 0 + u 1 := by
    rw [inner_vec]; ring
  have e2 : ⟪u, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫ = u 0 + u 1 := by
    rw [inner_vec]; ring
  have e3 : ⟪u, (!₂[1, -1] : EuclideanSpace ℝ (Fin 2))⟫ = u 0 - u 1 := by
    rw [inner_vec]; ring
  have e4 : ⟪u, (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2))⟫ = -u 0 - u 1 := by
    rw [inner_vec]; ring
  have e5 : ⟪u, (!₂[1, 2] : EuclideanSpace ℝ (Fin 2))⟫ = u 0 + 2 * u 1 := by
    rw [inner_vec]; ring
  rw [e1, e2, e3, e4, e5]
  exact max_identity (u 0) (u 1)

theorem meanWidth_pentagon :
    meanWidth (insert !₂[1, 2] (coordinateCubeCorners (Fin 2) 1)) (Finset.insert_nonempty _ _) =
      innerCubeWidth (Fin 2) + (√5 - 1) / 2 := by
  have hint := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → ℝ =>
    ∫ u, g u ∂stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (funext (support_pentagon_of (coordinateCubeCorners_nonempty (Fin 2) 1) corners_eq))
  simp only at hint
  rw [integral_add (integrable_support _ _) (integrable_support _ _),
    integral_add (integrable_support _ _) (integrable_support _ _)] at hint
  have h2 := meanWidth_pair (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 1]
  have h3 := meanWidth_triangle (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] !₂[1, 2]
  have d1 : dist (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 1] = 2 := by
    rw [dist_vec, show ((-1 : ℝ) - 1) ^ 2 + (1 - 1) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have d2 : dist (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 2] = 1 := by
    rw [dist_vec, show ((1 : ℝ) - 1) ^ 2 + (1 - 2) ^ 2 = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have d3 : dist (!₂[1, 2] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 1] = √5 := by
    rw [dist_vec]
    norm_num
  rw [d1] at h2
  rw [d1, d2, d3] at h3
  unfold meanWidth at h2 h3 ⊢
  unfold innerCubeWidth meanWidth
  have hsum := congrArg (Real.sqrt (2 * Real.pi) * ·) hint
  simp only [mul_add] at hsum
  linarith

end

end B0008
