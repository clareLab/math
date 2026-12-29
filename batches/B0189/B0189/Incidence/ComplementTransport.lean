module

public import B0189.Incidence.ComplementRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix SignMeasurements Resolution PlaneConfiguration
open scoped Classical ComplexOrder

def ComplementTest (i : Fin 4) {s : Finset MeasurementRow} (h : family.rows ⊆ s) :=
  ∀ j : Fin 4, ∃ u v : s, Nonempty (ComplementDirection (family.system h) (ray i) u) ∧
    AxisChange (family.system h).frameData 0 1 u j.castSucc 4 v ∧
    v.val.Disjoint (neighbour i)

theorem complement_test (i : Fin 4) :
    ∃ r : Finset MeasurementRow, ProjectiveRows r 625 625 ∧
      ∀ {s : Finset MeasurementRow} (h : family.rows ⊆ s), directionRows ⊆ s → r ⊆ s →
        ComplementTest i h := by
  let p := resolution i
  obtain ⟨x, hx, ex⟩ := (first_eval i).realize (by decide)
  obtain ⟨y, hy, ey⟩ := (second_eval i).realize (by decide)
  have ht := p.transport_bounds second 1 (by decide)
  have hu := p.rows_bounds (infinityRows first second) (by decide)
  have hv := p.transport_bounds first second (by decide)
  refine ⟨_, (((hx.union hy).union ht).union hu).union hv, ?_⟩
  intro s h hd hr j
  obtain ⟨hr, h₅⟩ := Finset.union_subset_iff.mp hr
  obtain ⟨hr, h₄⟩ := Finset.union_subset_iff.mp hr
  obtain ⟨hr, h₃⟩ := Finset.union_subset_iff.mp hr
  obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hr
  let hs := family.frameData_subset.trans h
  obtain ⟨A, hA, ha⟩ := ex hs _ (family.input_eq h) h₁
  obtain ⟨B, hB, hb⟩ := ey hs _ (family.input_eq h) h₂
  obtain ⟨U, hU, hu⟩ := transport hs hd (Regular.horizontal regular.right) h₃
    (by decide) (k := 1) (l := 2) (by decide) hb.horizontal
  obtain ⟨T, M, hl, hr, he, hm, hp⟩ := infinity hs regular h₄ ha hu.vertical
  have hj : j.castSucc ≠ 4 := (Fin.castSucc_lt_last j).ne
  obtain ⟨v, e, hv⟩ := transport hs hd regular h₅ (by decide) hj hp
  exact ⟨M, v, ⟨⟨A, B, U, T, hA, hB, hU, hl, hr, he, hm⟩⟩, e, complement_disjoint hv⟩

theorem complements :
    ∃ r : Finset MeasurementRow, ProjectiveRows r 2500 2500 ∧
      ∀ {s : Finset MeasurementRow} (h : family.rows ⊆ s), directionRows ⊆ s → r ⊆ s →
        ∀ i, ComplementTest i h := by
  choose r hr er using complement_test
  refine ⟨_, ProjectiveRows.biUnion r hr, ?_⟩
  intro s h hd hs i
  exact er i h hd (fun _ hx => hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
