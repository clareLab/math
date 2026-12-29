module

public import B0189.Incidence.FrameDataRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix SquareMeasurement PlaneConfiguration
open scoped Classical ComplexOrder

structure SignMeasurements (J : Type) where
  P : J → Effect
  positive : ∀ i, (P i).PosSemidef
  square : ∀ i, P i * P i = P i

namespace SignMeasurements

variable {J : Type} [Fintype J] (a : SignMeasurements J)

def binarySquare (i : J) := SquareMeasurement.sign (a.P i) (a.positive i) (a.square i)

def rows :=
  frameDataRows ∪ quadratic.rows ∪ Finset.univ.biUnion (fun i => (a.binarySquare i).rows)

theorem bounds : Bounds a.rows (152 + 24 * Fintype.card J) (24 * Fintype.card J) := by
  have hb := Bounds.biUnion Finset.univ (fun i => (a.binarySquare i).rows)
    (fun i _ => (a.binarySquare i).bounds (by decide))
  exact ((frameData_bounds.union (quadratic.bounds one_pos)).union hb).mono
    (by simp [mul_comm]) (by simp [mul_comm])

theorem projective {t : MeasurementRow} (h : t ∈ a.rows) : t.Projective := by
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact frameData_projective h
    · exact quadratic.rows_projective h
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (a.binarySquare i).rows_projective hi

theorem frameData_subset : frameDataRows ⊆ a.rows :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem quadratic_subset : quadratic.rows ⊆ a.rows :=
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

theorem binary_subset (i : J) : (a.binarySquare i).rows ⊆ a.rows :=
  fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

variable {s : Finset MeasurementRow} (h : a.rows ⊆ s)

def vertex : Option J → s
  | none => ⟨quadratic.value, h (a.quadratic_subset quadratic.value_mem)⟩
  | some i => ⟨(a.binarySquare i).value, h (a.binary_subset i (a.binarySquare i).value_mem)⟩

def system : EquationSystem (plane (a.frameData_subset.trans h)) (Option J) where
  frameData := frameData (a.frameData_subset.trans h)
  negative := ⟨negativePoint, h (a.frameData_subset (by simp [frameDataRows]))⟩
  supported := ⟨disjoint_axis 3 negativePoint (fun _ => ⟨rfl, rfl⟩),
    disjoint_axis 4 negativePoint (fun _ => ⟨rfl, rfl⟩)⟩
  vertical := disjoint_axis 1 negativePoint (fun _ => ⟨rfl, rfl⟩)
  opposite := scalar_disjoint (i := 0) (by decide) 1 1 (one_mul _) negativePoint
    (by simp [negativePoint, deterministic])
  vertex := a.vertex h
  squares := by
    let ha := axes_subset.trans (a.frameData_subset.trans h)
    rintro (_ | i)
    · exact ⟨quadratic.restrict ha (a.quadratic_subset.trans h)⟩
    · exact ⟨(a.binarySquare i).restrict ha ((a.binary_subset i).trans h)⟩

end SignMeasurements

end B0189.Incidence.MeasurementRow

end
