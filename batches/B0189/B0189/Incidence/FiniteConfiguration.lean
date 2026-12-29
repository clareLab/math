module

public import B0189.Incidence.NeighbourRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix SignMeasurements PlaneConfiguration Statements
open scoped Classical ComplexOrder

def next (i : Fin 4) := i + 1

theorem different : ∀ i, i ≠ next i := by decide

theorem configuration :
    ∃ (s : Finset MeasurementRow) (h : frameDataRows ⊆ s), Bounds s 7487 15541 ∧
      exceptional ∈ s ∧ (∀ t ∈ s, t ≠ exceptional → t.Projective) ∧
      Nonempty (Configuration (plane h) Index) := by
  obtain ⟨r, hr, hfr, er⟩ := equations
  obtain ⟨t, ht, et⟩ := complements
  obtain ⟨u, hu, eu⟩ := family.coefficient_rows
  have hw := Resolution.trivial.transport_bounds (coefficient 1) 1 one_pos
  have hb := ((((hr.union ht).union hu).union hw).union direction_bounds).union neighbour_bounds
  let w := Resolution.trivial.transportRows (coefficient 1) 1
  let b := r ∪ t ∪ u ∪ w ∪ directionRows ∪ neighbourRows
  let s := b ∪ {exceptional}
  have sub : b ⊆ s := Finset.subset_union_left
  obtain ⟨sub, hn⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨sub, hd⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨sub, hw'⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨sub, hu'⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨hr', ht'⟩ := Finset.union_subset_iff.mp sub
  have hf := hfr.trans hr'
  let hs := family.frameData_subset.trans hf
  have he : exceptional ∈ s := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have he' : Bounds {exceptional} 1 3 := by
    refine ⟨by simp, ?_⟩
    rw [excess, Finset.sum_singleton, exceptional_four.1]
  refine ⟨s, hs, hb.toBounds.union he', he, ?_, ?_⟩
  · intro v hv hne
    exact hb.projective v ((Finset.mem_union.mp hv).resolve_right
      (fun h => hne (Finset.mem_singleton.mp h)))
  obtain ⟨h₁, ⟨h₂⟩⟩ := er hf hr'
  obtain ⟨v, e, hv⟩ := eu hf hu'
  refine ⟨⟨family.system hf, h₁, ray, h₂, next, different, v, e, adjacent hn,
    ⟨exceptional, he⟩, exceptional_fifth, exceptional_neighbour, ?_, ?_, ?_⟩⟩
  · exact fun i => quadratic_point hs hn hd hw' hv (different i)
  · exact fun i j hj hij => unit_point hs hn hd hj (different i) hij
  · exact fun i => et hf hd ht' i (next i)

theorem separation :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  obtain ⟨s, h, hb, he, hp, ⟨c⟩⟩ := configuration
  exact separation_of_rows s (hb.mono (by decide) (by decide)) exceptional he exceptional_four
    hp (fun i => h (axes_subset (mem_axes i))) c

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
