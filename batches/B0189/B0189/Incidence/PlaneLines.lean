module

public import B0189.Incidence.PlaneRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix
open scoped Classical ComplexOrder

structure ProjectiveRows (s : Finset MeasurementRow) (k l : ℕ) : Prop extends Bounds s k l where
  projective : ∀ t ∈ s, t.Projective

theorem ProjectiveRows.union {s t : Finset MeasurementRow} {k l m n : ℕ}
    (h : ProjectiveRows s k l) (g : ProjectiveRows t m n) :
    ProjectiveRows (s ∪ t) (k + m) (l + n) :=
  ⟨h.toBounds.union g.toBounds, fun v hv =>
    (Finset.mem_union.mp hv).elim (h.projective v) (g.projective v)⟩

namespace Resolution

variable {n k : ℕ} (p : Resolution n)

abbrev Coordinates (n : ℕ) := Scalar n × Scalar n × Scalar n

def rows (r : Fin k → Coordinates n) : Finset MeasurementRow :=
  Finset.univ.image fun i => p.rowOf (r i).1 (r i).2.1 (r i).2.2

theorem rows_bounds (r : Fin k → Coordinates n) (hn : 0 < n) :
    ProjectiveRows (p.rows r) k (k * (n - 1)) := by
  constructor
  · apply Bounds.image
    · simp
    · intro i _
      rw [Nat.sub_add_cancel hn]
      exact p.rowOf_count _ _ _ hn
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact p.rowOf_projective _ _ _

variable {p} {s : Finset MeasurementRow} {r : Fin k → Coordinates n}

def atIndex (h : p.rows r ⊆ s) (i : Fin k) : s :=
  ⟨p.rowOf (r i).1 (r i).2.1 (r i).2.2, h (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

variable (p) (hs : frameDataRows ⊆ s)

theorem direction_point : p.Point (plane hs).direction.val 1 (-1) 0 := by
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;> rfl

theorem unit_point : p.Point (plane hs).unit.val 0 1 1 := by
  intro i j _
  change Fin (SquareMeasurement.unit 1).value.n at j
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul]
  · change (SquareMeasurement.unit 1).value.X j = _
    refine (SquareMeasurement.scalar_X 1 (by decide) 1 1 (one_mul _) j).trans ?_
    funext l
    fin_cases l <;> simp [direction, basis, triple]
  · change (SquareMeasurement.unit 1).value.Y j = _
    refine (SquareMeasurement.scalar_Y 1 (by decide) 1 1 (one_mul _) j).trans ?_
    funext l
    fin_cases l <;> simp [direction, basis, triple]

theorem horizontal_point : p.Point ((plane hs).axis 0).val 1 0 0 := by
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;>
    change basis 0 = _ <;> funext l <;> fin_cases l <;> simp [basis, triple]

theorem vertical_point : p.Point ((plane hs).axis 1).val 0 1 0 := by
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;>
    change basis 1 = _ <;> funext l <;> fin_cases l <;> simp [basis, triple]

theorem origin_point : p.Point ((plane hs).axis 2).val 0 0 1 := by
  intro i j _
  refine ⟨1, 1, ?_, ?_⟩ <;> rw [one_smul] <;>
    change basis 2 = _ <;> funext l <;> fin_cases l <;> simp [basis, triple]

end Resolution

end B0189.Incidence.MeasurementRow

end
