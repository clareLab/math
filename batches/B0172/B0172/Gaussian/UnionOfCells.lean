module

public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem measurableSet_biUnion_cells {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (S : Finset (Fin k)) : MeasurableSet (⋃ l ∈ S, A l) :=
  Finset.measurableSet_biUnion S fun l _ ↦ hA.1 l

theorem ae_sum_indicator_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) (S : Finset (Fin k))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∀ᵐ x ∂γ, ∑ l ∈ S, (A l).indicator f x = (⋃ l ∈ S, A l).indicator f x := by
  filter_upwards [hA.2] with x hx
  obtain ⟨l₀, hl₀, huniq⟩ := hx
  have hsum : ∑ l ∈ S, (A l).indicator f x = if l₀ ∈ S then f x else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ ?_) (fun h' ↦ absurd h h')]
      · exact Set.indicator_of_mem hl₀ f
      · exact Set.indicator_of_notMem (fun hx ↦ hl (huniq l hx)) f
    · refine Finset.sum_eq_zero fun l hl ↦ Set.indicator_of_notMem (fun hx ↦ ?_) f
      exact h (huniq l hx ▸ hl)
  rw [hsum]
  split_ifs with h
  · exact (Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l₀, h, hl₀⟩) f).symm
  · refine (Set.indicator_of_notMem (fun hx ↦ ?_) f).symm
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hx
    exact h (huniq l hxl ▸ hl)

theorem sum_setIntegral_eq_setIntegral_biUnion {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (S : Finset (Fin k)) {f : EuclideanSpace ℝ (Fin n) → F} (hf : Integrable f γ) :
    ∑ l ∈ S, ∫ x in A l, f x ∂γ = ∫ x in ⋃ l ∈ S, A l, f x ∂γ := by
  simp_rw [← integral_indicator (hA.1 _)]
  rw [← integral_indicator (measurableSet_biUnion_cells hA S),
    ← integral_finsetSum _ fun l _ ↦ hf.indicator (hA.1 l)]
  exact integral_congr_ae (ae_sum_indicator_eq hA S f)

theorem sum_measureReal_eq_measureReal_biUnion {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (S : Finset (Fin k)) :
    ∑ l ∈ S, (γ).real (A l) = (γ).real (⋃ l ∈ S, A l) := by
  have h := sum_setIntegral_eq_setIntegral_biUnion hA S (f := fun _ ↦ (1 : ℝ))
    (integrable_const 1)
  simpa [setIntegral_const] using h

theorem sum_moment_eq_moment_biUnion {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (S : Finset (Fin k)) :
    ∑ l ∈ S, moment (A l) = moment (⋃ l ∈ S, A l) :=
  sum_setIntegral_eq_setIntegral_biUnion hA S integrable_id_stdGaussian

end B0172
