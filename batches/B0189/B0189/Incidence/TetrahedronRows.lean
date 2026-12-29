module

public import B0189.Incidence.ProjectionFamily

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix UnitColumn Axes PlaneConfiguration SignMeasurements
open scoped Classical ComplexOrder

theorem axis_orthogonal {i j : Fin 3} (h : i ≠ j) :
    family.P (axisIndex i) * family.P (axisIndex j) = 0 :=
  (standard i).orthogonal _ (standard_orthogonal h)

theorem axes_sum :
    family.Realization 61 427 (fun h => SumEquation (family.system h)
      (axisIndex 0) (axisIndex 1) (axisIndex 2)) := by
  apply family.sum_rows (i := axisIndex 0) (j := axisIndex 1) (k := axisIndex 2)
    _ _ _ standard_sum <;>
    rw [axis_orthogonal (by decide), axis_orthogonal (by decide)]

theorem axes_zero :
    family.Realization 66 198 (fun h =>
      ZeroProduct (family.system h) (axisIndex 1) (axisIndex 2) ∧
      ZeroProduct (family.system h) (axisIndex 2) (axisIndex 1)) := by
  have u := axis_orthogonal (i := 1) (j := 2) (by decide)
  have v := axis_orthogonal (i := 2) (j := 1) (by decide)
  exact (family.zero_product_rows u v).and (family.zero_product_rows v u)

theorem ray_tests (i : Fin 4) :
    family.Realization 343 1633 (fun h =>
      Nonempty (SquareEquations (family.system h) (ray i)
        (oppositeIndex 0 (secondSign i)) (cell (.inr i) 3) (cell (.inr i) 8)) ∧
      ZeroProduct (family.system h) (oppositeIndex 1 (thirdSign i)) (ray i) ∧
      ZeroProduct (family.system h) (ray i) (oppositeIndex 1 (thirdSign i))) := by
  have ht := conditional (.inr i) (p := ray i) (q := oppositeIndex 0 (secondSign i))
    rfl (opposite_eq _ _)
  have u : family.P (ray i) * family.P (oppositeIndex 1 (thirdSign i)) = 0 := by
    rw [opposite_eq]
    exact (UnitColumn.tetrahedron i).orthogonal _ (second_orthogonal i)
  have v : family.P (oppositeIndex 1 (thirdSign i)) * family.P (ray i) = 0 := by
    rw [opposite_eq]
    exact UnitColumn.orthogonal _ _ (UnitColumn.symmetry _ _ (second_orthogonal i))
  exact ht.and ((family.zero_product_rows v u).and (family.zero_product_rows u v))

theorem tetrahedron_rows :
    family.Realization 2279 11081
      (fun h => Nonempty (TetrahedronEquations (family.system h) ray)) := by
  have h₁ := conditional (.inl 0) (p := axisIndex 0) (q := axisIndex 1) rfl rfl
  have h₂ := conditional (.inl 1) (p := axisIndex 0) (q := axisIndex 2) rfl rfl
  have hr := Realization.all (a := family) (fun i {_} h =>
    Nonempty (SquareEquations (family.system h) (ray i)
      (oppositeIndex 0 (secondSign i)) (cell (.inr i) 3) (cell (.inr i) 8)) ∧
    ZeroProduct (family.system h) (oppositeIndex 1 (thirdSign i)) (ray i) ∧
    ZeroProduct (family.system h) (ray i) (oppositeIndex 1 (thirdSign i))) ray_tests
  have f := ((h₁.and h₂).and ((split 0).and (split 1))).and ((axes_sum.and axes_zero).and hr)
  apply f.imp
  intro s h
  rintro ⟨⟨⟨⟨p⟩, ⟨q⟩⟩, u, v⟩, ⟨w, z, t⟩, r⟩
  refine ⟨⟨axisIndex 0, axisIndex 1, axisIndex 2, negative 0, positive 0, negative 1,
    positive 1, cell (.inl 0) 8, cell (.inl 1) 8, p, q, u, v, w, z, t, ?_, ?_, ?_⟩⟩
  · exact fun i => ⟨_, _, (r i).1⟩
  · exact fun i => (r i).2.1
  · exact fun i => (r i).2.2

theorem equations :
    ∃ r : Finset MeasurementRow, ProjectiveRows r 4439 13034 ∧ family.rows ⊆ r ∧
      ∀ {s : Finset MeasurementRow} (h : family.rows ⊆ s), r ⊆ s →
        SignEquations (family.system h) ∧
        Nonempty (TetrahedronEquations (family.system h) ray) := by
  obtain ⟨u, hu, eu⟩ := family.sign_rows
  obtain ⟨v, hv, ev⟩ := tetrahedron_rows
  have ha : ProjectiveRows family.rows (152 + 24 * Fintype.card Index)
      (24 * Fintype.card Index) := ⟨family.bounds, fun _ => family.projective⟩
  refine ⟨family.rows ∪ (u ∪ v), ?_, Finset.subset_union_left, ?_⟩
  · simpa only [card] using ha.union (hu.union hv)
  · intro s h hs
    have e := (Finset.union_subset_iff.mp hs).2
    exact ⟨eu h (Finset.union_subset_iff.mp e).1, ev h (Finset.union_subset_iff.mp e).2⟩

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
