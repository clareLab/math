module

public import B0172.Propeller.Value

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k m : ℕ}

theorem isPartition_extend {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (σ : Fin k ↪ Fin m) : IsPartition (Function.extend σ A fun _ ↦ ∅) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [σ.injective.extend_apply]
      exact hA.1 i
    · rw [Function.extend_apply' _ _ _ hj]
      exact MeasurableSet.empty
  · filter_upwards [hA.2] with x hx
    obtain ⟨i, hi, huniq⟩ := hx
    refine ⟨σ i, by show x ∈ _; rw [σ.injective.extend_apply]; exact hi, fun j hj ↦ ?_⟩
    change x ∈ _ at hj
    by_cases hj' : ∃ i', σ i' = j
    · obtain ⟨i', rfl⟩ := hj'
      rw [σ.injective.extend_apply] at hj
      rw [huniq i' hj]
    · rw [Function.extend_apply' _ _ _ hj'] at hj
      exact absurd hj (notMem_empty x)

theorem sum_extend {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (σ : Fin k ↪ Fin m)
    (g : Set (EuclideanSpace ℝ (Fin n)) → ℝ) (hg : g ∅ = 0) :
    ∑ j, g (Function.extend σ A (fun _ ↦ ∅) j) = ∑ i, g (A i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map σ)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [σ.injective.extend_apply]
  · intro j _ hj
    have hj' : ¬∃ i, σ i = j := fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)
    rw [Function.extend_apply' _ _ _ hj', hg]

theorem norm_moment_empty : ‖moment (∅ : Set (EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 0 := by
  rw [moment, Measure.restrict_empty, integral_zero_measure, norm_zero]
  norm_num

theorem sum_norm_moment_sq_le_of_three {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) : ∑ i, ‖moment (A i)‖ ^ 2 ≤ 9 / (8 * π) := by
  have hupper : kernelValue (1 : Matrix (Fin 3) (Fin 3) ℝ) A ≤
      phi 0 ^ 2 / 4 * (1 / edgeWeight 1 0 1 2 + 1 / edgeWeight 1 1 2 0 +
        1 / edgeWeight 1 2 0 1) := by
    refine three_label_upper 1 (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ hA
    all_goals simp only [edgeWeight, sixteenAreaSq, sqDist, Matrix.one_apply]
    all_goals norm_num
  have hval : phi 0 ^ 2 / 4 * (1 / edgeWeight 1 0 1 2 + 1 / edgeWeight 1 1 2 0 +
      1 / edgeWeight 1 2 0 1) = 9 / (8 * π) := by
    simp only [edgeWeight, sixteenAreaSq, sqDist, Matrix.one_apply]
    rw [phi_zero_sq]
    norm_num
    ring
  have hkv : kernelValue (1 : Matrix (Fin 3) (Fin 3) ℝ) A = ∑ i, ‖moment (A i)‖ ^ 2 := by
    simp only [kernelValue, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq]
  rw [← hkv]
  exact hupper.trans_eq hval

theorem sum_norm_moment_sq_le_of_le_three (hk : k ≤ 3) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) : ∑ i, ‖moment (A i)‖ ^ 2 ≤ 9 / (8 * π) := by
  have h := sum_norm_moment_sq_le_of_three (isPartition_extend hA (Fin.castLEEmb hk))
  exact (sum_extend (Fin.castLEEmb hk) (fun s ↦ ‖moment s‖ ^ 2)
    norm_moment_empty).symm.trans_le h

end B0172
