module

public import B0071.Distortion.Basic

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

noncomputable def maxAbs {N : ℕ} (x : Fin N → ℝ) : ℝ := ⨆ i, |x i|

theorem abs_le_maxAbs {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : |x i| ≤ maxAbs x :=
  le_ciSup (f := fun i ↦ |x i|) (Finite.bddAbove_range _) i

theorem maxAbs_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ maxAbs x :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem maxAbs_le {N : ℕ} {x : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
    maxAbs x ≤ c :=
  Real.iSup_le h hc

theorem exists_abs_eq_maxAbs {N : ℕ} (x : Fin (N + 1) → ℝ) : ∃ i, |x i| = maxAbs x :=
  exists_eq_ciSup_of_finite

theorem maxAbs_eq_max {N : ℕ} (x : Fin (N + 1) → ℝ) :
    maxAbs x = max |x 0| (maxAbs (Fin.tail x)) := by
  refine le_antisymm (maxAbs_le (le_max_of_le_left (abs_nonneg _)) fun i ↦ ?_)
    (max_le (abs_le_maxAbs x 0) (maxAbs_le (maxAbs_nonneg x) fun i ↦ abs_le_maxAbs x i.succ))
  refine Fin.cases (le_max_left _ _) (fun j ↦ ?_) i
  exact (abs_le_maxAbs (Fin.tail x) j).trans (le_max_right _ _)

@[fun_prop]
theorem measurable_maxAbs (N : ℕ) : Measurable (maxAbs : (Fin N → ℝ) → ℝ) :=
  Measurable.iSup fun i ↦ by fun_prop

theorem maxAbs_sq_le {N : ℕ} (x : Fin N → ℝ) : maxAbs x ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : maxAbs x ≤ √(∑ i, x i ^ 2) := maxAbs_le (Real.sqrt_nonneg _) fun i ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
      (Finset.mem_univ i))
  calc maxAbs x ^ 2 ≤ √(∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (maxAbs_nonneg x) h 2
    _ = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_sq_nonneg x)

theorem crossPolytope_finite (n d : ℕ) (h : n ≤ d) (r : ℝ) : (crossPolytope n d h r).Finite := by
  have : crossPolytope n d h r = (range fun i : Fin n ↦ EuclideanSpace.single (Fin.castLE h i) r)
      ∪ range fun i : Fin n ↦ EuclideanSpace.single (Fin.castLE h i) (-r) := by
    ext x
    simp only [crossPolytope, mem_ofPred_eq, mem_union, mem_range]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact Or.inl ⟨i, hi.symm⟩
      · exact Or.inr ⟨i, hi.symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, Or.inl hi.symm⟩
      · exact ⟨i, Or.inr hi.symm⟩
  rw [this]
  exact (finite_range _).union (finite_range _)

theorem single_ne_single_of_ne {d : ℕ} {l l' : Fin d} (h : l ≠ l') {r r' : ℝ} (hr : r ≠ 0) :
    EuclideanSpace.single l r ≠ EuclideanSpace.single l' r' := by
  intro he
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v l) he
  simp [h] at this
  exact hr this

theorem single_ne_single_of_value_ne {d : ℕ} (l : Fin d) {r r' : ℝ} (hr : r ≠ r') :
    EuclideanSpace.single l r ≠ EuclideanSpace.single l r' := by
  intro he
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v l) he
  simp at this
  exact hr this

noncomputable def coordinates {k d : ℕ} (h : k + 3 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    (Fin (k + 1) → ℝ) × (ℝ × ℝ) :=
  ((fun j ↦ x ⟨j + 1, by omega⟩), (x ⟨0, by omega⟩, x ⟨k + 2, by omega⟩))

theorem measurePreserving_coordinates_euclidean {k d : ℕ} (h : k + 3 ≤ d) :
    MeasurePreserving (coordinates h) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (productGaussian (k + 1)) :=
  (measurePreserving_coordinates (k + 1)).comp
    ((measurePreserving_castLE (by omega)).comp (measurePreserving_ofLp d))

noncomputable def restVoronoiAffine {k : ℕ} (m : ℝ) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) : ℝ :=
  m * max (-v.2.1) (maxAbs v.1) - m ^ 2 / 2

theorem maxVoronoiAffine_crossPolytope_diff {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin d)) :
    maxVoronoiAffine x (crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) =
      restVoronoiAffine m (coordinates h x) := by
  simp only [restVoronoiAffine, coordinates]
  have hR : ∀ j : Fin (k + 1), |x ⟨j + 1, by omega⟩| ≤
      maxAbs fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩ := fun j ↦
    abs_le_maxAbs (fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩) j
  have hM := le_max_right (-x ⟨0, by omega⟩) (maxAbs fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩)
  have hX := mul_le_mul_of_nonneg_left
    (le_max_left (-x ⟨0, by omega⟩) (maxAbs fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩)) hm.le
  refine maxVoronoiAffine_eq_of ((crossPolytope_finite _ _ _ _).sdiff) (fun b hb ↦ ?_) ?_
  · obtain ⟨⟨i, hi⟩, hb1⟩ := hb
    rw [mem_singleton_iff] at hb1
    induction i using Fin.cases with
    | zero =>
      rcases hi with rfl | rfl
      · exact absurd rfl hb1
      · rw [voronoiAffine_single]
        have e : x (Fin.castLE (by omega) (0 : Fin (k + 2))) = x ⟨0, by omega⟩ := rfl
        rw [e]
        nlinarith
    | succ j =>
      have e : x (Fin.castLE (by omega) j.succ) = x ⟨j + 1, by omega⟩ := rfl
      have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hR j).trans hM)) hm.le
      have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ((hR j).trans hM)) hm.le
      rcases hi with rfl | rfl
      · rw [voronoiAffine_single, e]
        nlinarith
      · rw [voronoiAffine_single, e]
        nlinarith
  · rcases le_total (maxAbs fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩) (-x ⟨0, by omega⟩)
      with hle | hle
    · refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (-m), ⟨⟨0, Or.inr rfl⟩, ?_⟩, ?_⟩
      · rw [mem_singleton_iff]
        exact single_ne_single_of_value_ne _ (by linarith)
      · rw [voronoiAffine_single, max_eq_left hle]
        ring
    · obtain ⟨j, hj⟩ := exists_abs_eq_maxAbs (fun j : Fin (k + 1) ↦ x ⟨j + 1, by omega⟩)
      beta_reduce at hj
      rw [max_eq_right hle, ← hj]
      have hne : (⟨j + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
        intro he
        have := congrArg Fin.val he
        simp at this
      rcases le_total 0 (x ⟨j + 1, by omega⟩) with hs | hs
      · refine ⟨EuclideanSpace.single ⟨j + 1, by omega⟩ m, ⟨⟨j.succ, Or.inl rfl⟩, ?_⟩, ?_⟩
        · rw [mem_singleton_iff]
          exact single_ne_single_of_ne hne hm.ne'
        · rw [voronoiAffine_single, abs_of_nonneg hs]
      · refine ⟨EuclideanSpace.single ⟨j + 1, by omega⟩ (-m), ⟨⟨j.succ, Or.inr rfl⟩, ?_⟩, ?_⟩
        · rw [mem_singleton_iff]
          exact single_ne_single_of_ne hne (by linarith)
        · rw [voronoiAffine_single, abs_of_nonpos hs]
          ring

end B0071
