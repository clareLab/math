module

public import B0189.Incidence.FiniteSquare

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix SquareMeasurement
open scoped Classical ComplexOrder

def diagonalPoint := deterministic ![1, -1, 0, 0, 0] ![1, -1, 0, 0, 0]
  (by norm_num [dotProduct, Fin.sum_univ_succ])

def negativePoint := deterministic ![-1, 0, 1, 0, 0] ![-1, 0, 1, 0, 0]
  (by norm_num [dotProduct, Fin.sum_univ_succ])

def diagonalNormal := deterministic ![1, 1, -1, 0, 0] ![1, 1, -1, 0, 0]
  (by norm_num [dotProduct, Fin.sum_univ_succ])

def frameDataRows : Finset MeasurementRow :=
  axes ∪ Finset.univ.biUnion (fun i => (unit i).rows) ∪
    {diagonalPoint, negativePoint, diagonalNormal}

theorem frameData_bounds : Bounds frameDataRows 128 0 := by
  have h : Bounds {diagonalPoint, negativePoint, diagonalNormal} 3 0 := by
    let r : Fin 3 → MeasurementRow := ![diagonalPoint, negativePoint, diagonalNormal]
    have he : Finset.univ.image r = {diagonalPoint, negativePoint, diagonalNormal} := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      simp [r]
    rw [← he]
    apply Bounds.image (m := 0)
    · simp
    · intro i _
      fin_cases i <;> exact le_rfl
  have h' := Bounds.biUnion Finset.univ (fun i => (unit i).rows)
    (fun i _ => (unit i).bounds one_pos)
  exact ((axes_bounds.union h').union h).mono (by simp) (by simp)

theorem frameData_projective {t : MeasurementRow} (h : t ∈ frameDataRows) : t.Projective := by
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact axis_projective _
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact (unit i).rows_projective hi
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> exact fun _ => IsIdempotentElem.one

theorem scalar_disjoint {i : Fin 5} (hi : i ≠ 2) (x y : ℂ) (h : x * y = 1)
    (t : MeasurementRow) (ht : ∀ j, y * t.X j i + t.X j 2 = 0 ∧ x * t.Y j i + t.Y j 2 = 0) :
    t.Disjoint (scalar i x y h).value := by
  intro j k _
  rw [scalar_X i hi, scalar_Y i hi, direction, direction, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, basis_left, basis_left, basis_right, basis_right]
  exact ht j

variable {s : Finset MeasurementRow} (h : frameDataRows ⊆ s)

theorem axes_subset : axes ⊆ frameDataRows :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem unit_subset (i : Fin 5) : (unit i).rows ⊆ frameDataRows :=
  fun _ hv => Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩))

def plusPoint (i : Fin 5) : s := ⟨(unit i).value, h (unit_subset i (unit i).value_mem)⟩

def plane : PlaneConfiguration (Restricted s) where
  axis := coordinate (axes_subset.trans h)
  disjoint := axis_disjoint
  direction := ⟨diagonalPoint, h (by simp [frameDataRows])⟩
  unit := plusPoint h 1

def frameData : (plane h).FrameData where
  plus := plusPoint h
  squares i hi := by
    have e := (unit i).restrict (axes_subset.trans h) ((unit_subset i).trans h)
    change SquareConfiguration _ (coordinate _ (permutation i 0))
      (coordinate _ (permutation i 1)) (plusPoint h i) at e
    rw [permutation_zero, permutation_one i hi] at e
    exact ⟨e⟩
  unit := rfl
  direction := by
    refine ⟨⟨disjoint_axis 3 diagonalPoint (fun _ => ⟨rfl, rfl⟩),
      disjoint_axis 4 diagonalPoint (fun _ => ⟨rfl, rfl⟩)⟩,
      ⟨diagonalNormal, h (by simp [frameDataRows])⟩,
      ⟨disjoint_axis 3 diagonalNormal (fun _ => ⟨rfl, rfl⟩),
        disjoint_axis 4 diagonalNormal (fun _ => ⟨rfl, rfl⟩)⟩, ?_, ?_, ?_⟩
    · exact scalar_disjoint (i := 0) (by decide) 1 1 (one_mul _) diagonalNormal
        (by simp [diagonalNormal, deterministic])
    · exact scalar_disjoint (i := 1) (by decide) 1 1 (one_mul _) diagonalNormal
        (by simp [diagonalNormal, deterministic])
    · change diagonalNormal.Disjoint diagonalPoint
      intro i j _
      change (![1, 1, -1, 0, 0] : Vector) ⬝ᵥ ![1, -1, 0, 0, 0] = 0 ∧
        (![1, -1, 0, 0, 0] : Vector) ⬝ᵥ ![1, 1, -1, 0, 0] = 0
      norm_num [dotProduct, Fin.sum_univ_succ]
  support := disjoint_axis 2 diagonalPoint (fun _ => ⟨rfl, rfl⟩)

end B0189.Incidence.MeasurementRow

end
