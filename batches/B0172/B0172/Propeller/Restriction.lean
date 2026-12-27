module

public import B0172.Propeller.ThreeCells

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k m : ℕ}

theorem moment_eq_zero_of_null {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : stdGaussian (EuclideanSpace ℝ (Fin n)) S = 0) : moment S = 0 := by
  rw [moment, Measure.restrict_eq_zero.2 hS, integral_zero_measure]

theorem isPartition_comp {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin m ↪ Fin k)
    (hnull : ∀ i, (∀ j, σ j ≠ i) → stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0) :
    IsPartition fun j ↦ A (σ j) := by
  refine ⟨fun j ↦ hA.1 (σ j), ?_⟩
  have hout : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ i, (∀ j, σ j ≠ i) → x ∉ A i := by
    refine ae_all_iff.2 fun i ↦ ?_
    by_cases h : ∀ j, σ j ≠ i
    · exact (measure_eq_zero_iff_ae_notMem.1 (hnull i h)).mono fun x hx _ ↦ hx
    · exact ae_of_all _ fun x h' ↦ (h h').elim
  filter_upwards [hA.2, hout] with x hx hxo
  obtain ⟨l, hl, huniq⟩ := hx
  have hex : ∃ j, σ j = l := by
    by_contra h
    push Not at h
    exact hxo l h hl
  obtain ⟨j, rfl⟩ := hex
  refine ⟨j, hl, fun j' hj' ↦ σ.injective (huniq (σ j') hj')⟩

theorem sum_comp {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (σ : Fin m ↪ Fin k)
    (hnull : ∀ i, (∀ j, σ j ≠ i) → stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0) :
    ∑ j, ‖moment (A (σ j))‖ ^ 2 = ∑ i, ‖moment (A i)‖ ^ 2 := by
  refine (Finset.sum_map Finset.univ σ fun i ↦ ‖moment (A i)‖ ^ 2).symm.trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hi' : ∀ j, σ j ≠ i := fun j hj ↦ hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
  show ‖moment (A i)‖ ^ 2 = 0
  rw [moment_eq_zero_of_null (hnull i hi'), norm_zero]
  norm_num

theorem propeller_equality_of_three_nonnull {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (σ : Fin 3 ↪ Fin k)
    (hnull : ∀ i, (∀ j, σ j ≠ i) → stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0) :
    (∑ i, ‖moment (A i)‖ ^ 2 ≤ 9 / (8 * π)) ∧
      (∑ i, ‖moment (A i)‖ ^ 2 = 9 / (8 * π) →
        2 ≤ n ∧ ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
          ∀ i, A i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))] propeller u v σ i) := by
  have hB := isPartition_comp hA σ hnull
  have hsum := sum_comp (A := A) σ hnull
  refine ⟨hsum.symm.trans_le (sum_norm_moment_sq_le_of_three hB), fun hF ↦ ?_⟩
  obtain ⟨hn, _, u, v, hu, hv, huv, h⟩ := three_cells_equality hB (hsum.trans hF)
  refine ⟨hn, u, v, hu, hv, huv, fun i ↦ ?_⟩
  by_cases hi : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := hi
    have h1 : propeller u v σ (σ j) = propeller u v (Function.Embedding.refl (Fin 3)) j :=
      (propeller_apply_self u v σ j).trans (propeller_apply_self u v _ j).symm
    rw [h1]
    exact h j
  · push Not at hi
    rw [propeller_apply_of_notMem u v σ hi]
    exact ae_eq_empty.2 (hnull i hi)

end B0172
