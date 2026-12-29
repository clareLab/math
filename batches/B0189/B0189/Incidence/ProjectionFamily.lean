module

public import B0189.Incidence.CoordinateRays

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.ProjectionFamily

open Matrix UnitColumn Axes PlaneConfiguration
open scoped ComplexOrder

abbrev PairIndex := Fin 2 ⊕ Fin 4

abbrev Index := Fin 3 ⊕ Fin 4 ⊕ Fin 2 ⊕ PairIndex × Fin 9

theorem card : Fintype.card Index = 63 := by simp [Index, PairIndex]

def axisIndex (i : Fin 3) : Index := .inl i

def ray (i : Fin 4) : Index := .inr (.inl i)

def positive (i : Fin 2) : Index := .inr (.inr (.inl i))

def cell (j : PairIndex) (i : Fin 9) : Index := .inr (.inr (.inr (j, i)))

def negative (i : Fin 2) := cell (.inl i) 3

def oppositeIndex (i : Fin 2) (s : Bool) : Index := if s then positive i else negative i

def left : PairIndex → UnitColumn
  | .inl _ => standard 0
  | .inr i => UnitColumn.tetrahedron i

def right : PairIndex → UnitColumn
  | .inl i => standard i.succ
  | .inr i => opposite 1 (by decide) (secondSign i)

theorem perpendicular (j : PairIndex) : (left j).vectorᴴ * (right j).vector = 0 := by
  cases j with
  | inl i => exact standard_orthogonal (Fin.succ_ne_zero i).symm
  | inr i => exact first_orthogonal i

def square (j : PairIndex) := (left j).square (right j) (perpendicular j)

def cells (s : IsometricSquare) : Fin 9 → Projection :=
  ![s.cell 0 1, s.cell 0 2, s.cell 1 0, s.cell 1 1, s.cell 1 2,
    s.cell 2 0, s.cell 2 1, s.cell 2 2, s.support]

def projection : Index → Projection
  | .inl i => (standard i).projection
  | .inr (.inl i) => (UnitColumn.tetrahedron i).projection
  | .inr (.inr (.inl i)) => ((standard 0).plus (standard i.succ)
      (standard_orthogonal (Fin.succ_ne_zero i).symm)).projection
  | .inr (.inr (.inr (j, i))) => cells (square j) i

def family : SignMeasurements Index where
  P i := (projection i).val
  positive i := (projection i).positive
  square i := (projection i).square

theorem ray_eq (i : Fin 4) : family.P (ray i) = rayProjection i := tetrahedron_projection i

theorem negative_eq (i : Fin 2) :
    family.P (negative i) = ((standard 0).minus (standard i.succ)
      (standard_orthogonal (Fin.succ_ne_zero i).symm)).projection.val :=
  ((standard 0).minus_eq _ (standard_orthogonal (Fin.succ_ne_zero i).symm)).symm

theorem opposite_eq (i : Fin 2) (s : Bool) :
    family.P (oppositeIndex i s) =
      (opposite i.succ (Fin.succ_ne_zero i).symm s).projection.val := by
  cases s
  · exact negative_eq i
  · rfl

theorem conditional (j : PairIndex) {p q : Index}
    (hp : family.P p = (left j).projection.val) (hq : family.P q = (right j).projection.val) :
    family.Realization 277 1435 (fun h => Nonempty
      (SquareEquations (family.system h) p q (cell j 3) (cell j 8))) := by
  apply family.conditional_rows (b := cell j 0) (c := cell j 1) (d := cell j 2)
    (f := cell j 4) (g := cell j 5) (j := cell j 6) (i := cell j 7)
  rw [hp, hq]
  exact (left j).conditions (right j) (perpendicular j)

theorem split (i : Fin 2) :
    family.Realization 113 527 (fun h =>
      Split (family.system h) (positive i) (negative i) (cell (.inl i) 8)) := by
  let x := standard 0
  let y := standard i.succ
  have he : x.vectorᴴ * y.vector = 0 := standard_orthogonal (Fin.succ_ne_zero i).symm
  have hz := x.plus_minus y he
  apply family.split_rows
  · rw [negative_eq]
    exact (x.plus y he).orthogonal _ hz
  · rw [negative_eq]
    exact (x.minus y he).orthogonal _ ((x.plus y he).symmetry _ hz)
  · rw [negative_eq]
    exact x.split y he

end B0189.Incidence.MeasurementRow.ProjectionFamily

end
