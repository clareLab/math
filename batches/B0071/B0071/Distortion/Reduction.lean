module

public import B0071.Distortion.CrossPolytope

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

noncomputable def planeVector {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ a + ∑ j : Fin (k + 1),
    EuclideanSpace.single ⟨j + 1, by omega⟩ (β j) + EuclideanSpace.single ⟨k + 2, by omega⟩ z

noncomputable def movedVoronoiAffine {k : ℕ} (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) : ℝ :=
  a * v.2.1 + ∑ j, β j * v.1 j + z * v.2.2 - (a ^ 2 + ∑ j, β j ^ 2 + z ^ 2) / 2

theorem inner_planeVector {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, planeVector h β a z⟫ = a * x ⟨0, by omega⟩ + ∑ j : Fin (k + 1), β j * x ⟨j + 1, by omega⟩ +
      z * x ⟨k + 2, by omega⟩ := by
  simp [planeVector, inner_add_right, inner_sum, EuclideanSpace.inner_single_right]

theorem planeVector_apply_zero {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    planeVector h β a z ⟨0, by omega⟩ = a := by
  have e := EuclideanSpace.inner_single_left (⟨0, by omega⟩ : Fin d) (1 : ℝ) (planeVector h β a z)
  rw [inner_planeVector] at e
  simp at e
  linarith

theorem planeVector_apply_succ {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (i : Fin (k + 1)) : planeVector h β a z ⟨i + 1, by omega⟩ = β i := by
  have e := EuclideanSpace.inner_single_left (⟨i + 1, by omega⟩ : Fin d) (1 : ℝ)
    (planeVector h β a z)
  rw [inner_planeVector] at e
  have hi : k + 1 ≠ (i : ℕ) := by have := i.isLt; omega
  simp [Fin.val_inj, hi] at e
  linarith

theorem planeVector_apply_last {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    planeVector h β a z ⟨k + 2, by omega⟩ = z := by
  have e := EuclideanSpace.inner_single_left (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)
    (planeVector h β a z)
  rw [inner_planeVector] at e
  have hz : ∀ x : Fin (k + 1), (x : ℕ) ≠ k + 1 := fun x ↦ by have := x.isLt; omega
  simp [hz] at e
  linarith

theorem norm_sq_planeVector {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    ‖planeVector h β a z‖ ^ 2 = a ^ 2 + ∑ j, β j ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_planeVector, planeVector_apply_zero,
    planeVector_apply_last]
  simp_rw [planeVector_apply_succ]
  simp only [sq]

theorem voronoiAffine_planeVector {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    voronoiAffine x (planeVector h β a z) = movedVoronoiAffine β a z (coordinates h x) := by
  rw [voronoiAffine, inner_planeVector, norm_sq_planeVector]
  rfl

theorem planeVector_sub {k d : ℕ} (h : k + 3 ≤ d) (β β' : Fin (k + 1) → ℝ) (a a' z z' : ℝ) :
    planeVector h β a z - planeVector h β' a' z' = planeVector h (β - β') (a - a') (z - z') := by
  simp only [planeVector, Pi.sub_apply, PiLp.single_sub, Finset.sum_sub_distrib]
  abel

theorem planeVector_zero_left {k d : ℕ} (h : k + 3 ≤ d) (m : ℝ) :
    planeVector h 0 m 0 = EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m := by
  have hz : ∀ l : Fin d, EuclideanSpace.single l (0 : ℝ) = 0 := fun l ↦
    (PiLp.single_eq_zero_iff 2 l).2 rfl
  simp [planeVector, hz]

theorem norm_planeVector_sub_single {k d : ℕ} (h : k + 3 ≤ d) (β : Fin (k + 1) → ℝ) (a z m : ℝ) :
    ‖planeVector h β a z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m‖ ^ 2 =
      (a - m) ^ 2 + ∑ j, β j ^ 2 + z ^ 2 := by
  rw [← planeVector_zero_left h m, planeVector_sub, norm_sq_planeVector]
  simp

theorem exists_planeVector_distortion_eq {k d : ℕ} (h : k + 3 ≤ d) (m : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ β a z, 0 ≤ z ∧
      ‖planeVector h β a z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m‖ =
        ‖y - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m‖ ∧
      distortion ((crossPolytope (k + 2) d (by omega) m \
          {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {planeVector h β a z}) =
        distortion ((crossPolytope (k + 2) d (by omega) m \
          {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {y}) := by
  set β : Fin (k + 1) → ℝ := fun j ↦ y ⟨j + 1, by omega⟩
  set a := y ⟨0, by omega⟩
  set w := y - planeVector h β a 0
  have hw0 : w ⟨0, by omega⟩ = 0 := by
    simp only [w, PiLp.sub_apply, planeVector_apply_zero, a, sub_self]
  have hw1 : ∀ j : Fin (k + 1), w ⟨j + 1, by omega⟩ = 0 := fun j ↦ by
    simp only [w, PiLp.sub_apply, planeVector_apply_succ, β, sub_self]
  refine ⟨β, a, ‖w‖, norm_nonneg _, ?_⟩
  set y' := planeVector h β a ‖w‖
  have horth : ⟪w, planeVector h β a 0⟫ = 0 := by
    rw [inner_planeVector, hw0]
    simp [hw1]
  have hnorm : ‖y‖ = ‖y'‖ := by
    have e1 : y = planeVector h β a 0 + w := by simp [w]
    have h1 := norm_add_sq_real (planeVector h β a 0) w
    rw [real_inner_comm, horth, ← e1, norm_sq_planeVector] at h1
    have h2 := norm_sq_planeVector h β a ‖w‖
    have h3 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 := by rw [h1, h2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  obtain ⟨Q, hQy, hQ⟩ := exists_reflection hnorm
  have hdiff0 : (y - y') ⟨0, by omega⟩ = 0 := by
    simp only [y', PiLp.sub_apply, planeVector_apply_zero, a, sub_self]
  have hdiff1 : ∀ j : Fin (k + 1), (y - y') ⟨j + 1, by omega⟩ = 0 := fun j ↦ by
    simp only [y', PiLp.sub_apply, planeVector_apply_succ, β, sub_self]
  have hfix : ∀ b ∈ crossPolytope (k + 2) d (by omega) m, Q b = b := by
    rintro b ⟨i, hi⟩
    apply hQ
    induction i using Fin.cases with
    | zero =>
      rcases hi with rfl | rfl <;>
      · rw [EuclideanSpace.inner_single_left]
        have e : (y - y') (Fin.castLE (by omega) (0 : Fin (k + 2))) =
          (y - y') ⟨0, by omega⟩ := rfl
        rw [e, hdiff0]
        simp
    | succ j =>
      rcases hi with rfl | rfl <;>
      · rw [EuclideanSpace.inner_single_left]
        have e : (y - y') (Fin.castLE (by omega) j.succ) = (y - y') ⟨j + 1, by omega⟩ := rfl
        rw [e, hdiff1]
        simp
  have hp : EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m ∈
      crossPolytope (k + 2) d (by omega) m := ⟨0, Or.inl rfl⟩
  have hQp := hfix _ hp
  refine ⟨?_, ?_⟩
  · have e := Q.norm_map (y - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m)
    rw [map_sub, hQy, hQp] at e
    exact e
  · rw [← distortion_image_linearIsometryEquiv Q ((crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {y}), image_union,
      image_sdiff Q.injective, Set.EqOn.image_eq_self (f := Q) hfix,
      image_singleton, image_singleton, hQp, hQy]

theorem crossRadius_eq_integral_maxAbs (n d : ℕ) (h : n ≤ d) :
    crossRadius n d h = ∫ x, maxAbs x ∂gaussianPi n :=
  integral_comp_of_measurePreserving (measurePreserving_euclidean_castLE h)
    (measurable_maxAbs n).aestronglyMeasurable

theorem crossPolytope_diff_nonempty {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m) :
    (crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (-m), ⟨⟨0, Or.inr rfl⟩,
    fun he ↦ single_ne_single_of_value_ne _ (by linarith : -m ≠ m) (mem_singleton_iff.1 he)⟩⟩

theorem distortion_one_site {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m)
    (y : EuclideanSpace ℝ (Fin d)) :
    distortion ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {y}) =
      d - 2 * ∫ x, max (restVoronoiAffine m (coordinates h x)) (voronoiAffine x y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hne := crossPolytope_diff_nonempty h hm
  have hfin := (crossPolytope_finite (k + 2) d (by omega) m).sdiff
    (t := {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m})
  rw [distortion_eq_maxVoronoiAffine (hfin.union (finite_singleton y)) (hne.mono subset_union_left)]
  have e : ∀ x, maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {y}) =
      max (restVoronoiAffine m (coordinates h x)) (voronoiAffine x y) := fun x ↦ by
    rw [maxVoronoiAffine_union hfin (finite_singleton y) hne (singleton_nonempty y),
      maxVoronoiAffine_crossPolytope_diff h hm, maxVoronoiAffine_singleton]
  simp_rw [e]

theorem distortion_one_site_planeVector {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m)
    (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    distortion ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {planeVector h β a z}) =
      d - 2 * ∫ v, max (restVoronoiAffine m v) (movedVoronoiAffine β a z v)
        ∂productGaussian (k + 1) := by
  rw [distortion_one_site h hm]
  simp_rw [voronoiAffine_planeVector]
  rw [integral_comp_of_measurePreserving (measurePreserving_coordinates_euclidean h)
    (g := fun v ↦ max (restVoronoiAffine m v) (movedVoronoiAffine β a z v))
    (by unfold restVoronoiAffine movedVoronoiAffine; fun_prop)]

end B0071
