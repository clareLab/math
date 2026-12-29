module

public import B0189.Incidence.DirectionRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix PlaneConfiguration

theorem third_axis : ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k := by decide

variable {s : Finset MeasurementRow} (hs : frameDataRows ⊆ s) (hd : directionRows ⊆ s)

theorem negative_direction {i j : Fin 5} (h : i ≠ j) :
    Direction (frameData hs) i j true (directionAt hd i j 1) := by
  obtain ⟨k, hi, hj⟩ := third_axis i j
  have hm := fixed_difference hd h
  have ha : (plane hs).OnAxes {i, j} (directionAt hd i j 1) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hm.axis l (by simp [basis, Ne.symm hl.1, Ne.symm hl.2])
  have he : (basis i + basis j) ⬝ᵥ (basis i - basis j) = 0 := by
    rw [add_dotProduct, basis_left, basis_left]
    simp [basis, h, h.symm]
  by_cases hu : i = 2
  · subst i
    rw [add_comm] at he
    exact .minus h hi hj (.reverse (.base j h.symm)) ha ((fixed_plus hs h.symm).disjoint hm he)
  by_cases hv : j = 2
  · subst j
    exact .minus h hi hj (.base i h) ha ((fixed_plus hs h).disjoint hm he)
  have hn := fixed_normal hd h hu hv
  apply Direction.line h hu hv
  · refine ⟨?_, directionAt hd i j 2, ?_, ?_, ?_, ?_⟩
    · intro l hl
      apply ha
      simp at hl ⊢
      exact ⟨hl.1, hl.2.1⟩
    · intro l hl
      simp at hl
      exact hn.axis l (by simp [basis, Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2])
    · apply hn.disjoint (fixed_plus hs hu)
      rw [sub_dotProduct, add_dotProduct, basis_left, basis_left, basis_left]
      simp [basis, hu, Ne.symm hu, h, Ne.symm hv]
    · apply hn.disjoint (fixed_plus hs hv)
      rw [sub_dotProduct, add_dotProduct, basis_left, basis_left, basis_left]
      simp [basis, hv, Ne.symm hv, h.symm, Ne.symm hu]
    · apply hn.disjoint hm
      rw [sub_dotProduct, he, basis_left]
      simp [basis, hu, hv]
  · exact hm.axis 2 (by simp [basis, hu, hv])

theorem positive_direction {i j : Fin 5} (h : i ≠ j) :
    Direction (frameData hs) i j false (directionAt hd i j 0) := by
  obtain ⟨k, hi, hj⟩ := third_axis i j
  have hp := fixed_sum hd h
  refine .plus h hi hj (negative_direction hs hd h) ?_ ?_
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hp.axis l (by simp [basis, Ne.symm hl.1, Ne.symm hl.2])
  · apply (fixed_difference hd h).disjoint hp
    rw [sub_dotProduct, basis_left, basis_left]
    simp [basis, h, h.symm]

end B0189.Incidence.MeasurementRow

end
