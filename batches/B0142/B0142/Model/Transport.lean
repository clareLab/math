module

public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

namespace B0142

open MeasureTheory Set

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem isHahnDecomposition_map {μ ν : Measure α} {s : Set α} (hs : IsHahnDecomposition μ ν s)
    (e : α ≃ᵐ β) : IsHahnDecomposition (μ.map e) (ν.map e) (e.symm ⁻¹' s) := by
  have hpre : e ⁻¹' (e.symm ⁻¹' s) = s := e.preimage_symm_preimage s
  have ht : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs.measurableSet
  refine ⟨ht, ?_, ?_⟩
  · rw [Measure.restrict_map e.measurable ht, Measure.restrict_map e.measurable ht, hpre]
    exact Measure.map_mono hs.le_on e.measurable
  · rw [Measure.restrict_map e.measurable ht.compl, Measure.restrict_map e.measurable ht.compl,
      preimage_compl, hpre]
    exact Measure.map_mono hs.ge_on_compl e.measurable

theorem tvDist_map_measurableEquiv (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) : tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hpre : e ⁻¹' (e.symm ⁻¹' s) = s := e.preimage_symm_preimage s
  have ht : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs.measurableSet
  have hr : ∀ (ρ : Measure α) (u : Set β), MeasurableSet u → (ρ.map e).real u = ρ.real (e ⁻¹' u) :=
    fun ρ u hu ↦ by rw [measureReal_def, measureReal_def, Measure.map_apply e.measurable hu]
  rw [(isHahnDecomposition_map hs e).tvDist_eq, hs.tvDist_eq, hr _ _ ht, hr _ _ ht,
    hr _ _ ht.compl, hr _ _ ht.compl, preimage_compl, hpre]

end B0142
