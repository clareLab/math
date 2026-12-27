module

public import B0172.Propeller.Duality

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

def argmaxCell (w : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j, ⟪w j, x⟫ ≤ ⟪w i, x⟫) ∧ ∀ j < i, ⟪w j, x⟫ < ⟪w i, x⟫}

theorem measurableSet_argmaxCell (w : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    MeasurableSet (argmaxCell w i) := by
  have h : argmaxCell w i = (⋂ j, {x | ⟪w j, x⟫ ≤ ⟪w i, x⟫}) ∩
      ⋂ j ∈ {j | j < i}, {x | ⟪w j, x⟫ < ⟪w i, x⟫} := by
    ext x
    simp [argmaxCell]
  rw [h]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦
      measurableSet_lt (by fun_prop) (by fun_prop))

theorem existsUnique_mem_argmaxCell [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ∃! i, x ∈ argmaxCell w i := by
  obtain ⟨i₀, hi₀⟩ := exists_maxInner_eq w x
  have hne : (Finset.univ.filter fun j ↦ ⟪w j, x⟫ = maxInner w x).Nonempty :=
    ⟨i₀, by simp [hi₀]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hi hmin
  have hmem : x ∈ argmaxCell w i := by
    refine ⟨fun j ↦ (inner_le_maxInner w x j).trans hi.ge, fun j hj ↦ ?_⟩
    refine lt_of_le_of_ne ((inner_le_maxInner w x j).trans hi.ge) fun h ↦ ?_
    exact absurd (hmin j (h.trans hi)) (not_le.2 hj)
  refine ⟨i, hmem, fun i' hi' ↦ ?_⟩
  rcases lt_trichotomy i' i with h | h | h
  · exact absurd (hi'.1 i) (not_le.2 (hmem.2 i' h))
  · exact h
  · exact absurd (hmem.1 i') (not_le.2 (hi'.2 i h))

theorem isPartition_argmaxCell [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsPartition (argmaxCell w) :=
  ⟨measurableSet_argmaxCell w, ae_of_all _ (existsUnique_mem_argmaxCell w)⟩

theorem sum_inner_moment_argmaxCell [NeZero k] (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∑ i, ⟪w i, moment (argmaxCell w i)⟫ =
      ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← sum_setIntegral (isPartition_argmaxCell w) (integrable_maxInner w)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_moment]
  refine setIntegral_congr_fun (measurableSet_argmaxCell w i) fun x hx ↦ ?_
  exact le_antisymm (inner_le_maxInner w x i) (maxInner_le hx.1)

theorem exists_isMaximal_partition [NeZero k] :
    ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
        ∑ i, ‖moment (A' i)‖ ^ 2 ≤ ∑ i, ‖moment (A i)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨argmaxCell 0, isPartition_argmaxCell 0, fun A' _ ↦ ?_⟩
    have h : ∀ s : Set (EuclideanSpace ℝ (Fin 0)), moment s = 0 := fun s ↦ Subsingleton.elim _ _
    simp [h]
  obtain ⟨w, hw, hmax⟩ := exists_isMaxOn_expectedMaximum (k := k) hn
  refine ⟨argmaxCell w, isPartition_argmaxCell w, fun A' hA' ↦ ?_⟩
  refine (sum_norm_moment_sq_le hA' hmax).trans ?_
  have h1 := sum_inner_moment_argmaxCell w
  have h2 : ∑ i, ⟪w i, moment (argmaxCell w i)⟫ ≤
      √(∑ i, ‖moment (argmaxCell w i)‖ ^ 2) := sum_inner_le_sqrt w _ hw
  rw [h1] at h2
  calc expectedMaximum w ^ 2 ≤ √(∑ i, ‖moment (argmaxCell w i)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (expectedMaximum_nonneg w) h2 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

end B0172
