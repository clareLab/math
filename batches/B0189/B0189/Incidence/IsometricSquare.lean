module

public import B0189.Incidence.ProjectionContexts

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix MagicSquare Statements
open scoped ComplexOrder

structure IsometricSquare where
  V : Matrix (Fin 6) (Fin 4) ℂ
  isometry : Vᴴ * V = 1

namespace IsometricSquare

variable (a : IsometricSquare)

def image (P : Operator) : Effect := a.V * P * a.Vᴴ

theorem image_mul (P Q : Operator) : a.image P * a.image Q = a.image (P * Q) := by
  rw [image, image, image, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ a.Vᴴ, a.isometry, Matrix.mul_one, Matrix.mul_assoc a.V P]

theorem image_add (P Q : Operator) : a.image (P + Q) = a.image P + a.image Q := by
  simp [image, Matrix.mul_add, Matrix.add_mul]

theorem image_zero : a.image 0 = 0 := by simp [image]

def support : Projection where
  val := a.image 1
  positive := PosSemidef.one.mul_mul_conjTranspose_same _
  square := by rw [a.image_mul, Matrix.one_mul]

def outcome (i : Fin 6) (x : Outcome) := a.image (pureProjection (i, x))

theorem positive (i : Fin 6) (x : Outcome) : (a.outcome i x).PosSemidef :=
  (pureProjection_positive _).mul_mul_conjTranspose_same _

theorem context (i : Fin 6) : IsContext (a.outcome i) a.support.val := by
  constructor
  · change (∑ x, a.V * pureProjection (i, x) * a.Vᴴ) = a.V * 1 * a.Vᴴ
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, pureProjection_total]
  · intro x y
    rw [outcome, outcome, a.image_mul, (pureProjection_context i).mul]
    split
    · rfl
    · exact a.image_zero

def row (i : Fin 3) := a.outcome (rowIndex i (false, false)).1

def col (j : Fin 3) := a.outcome (columnIndex j (false, false)).1

theorem square : IsSquare a.row a.col a.support.val := by
  refine ⟨fun _ => a.context _, fun _ => a.context _, ?_⟩
  intro i j x y h
  change a.image (pureProjection (rowIndex i x)) * a.image (pureProjection (columnIndex j y)) = 0
  rw [a.image_mul, pureProjection_square.conflict i j x y h, a.image_zero]

def cell (i j : Fin 3) : Projection :=
  Projection.component (a.square.row i) (a.positive _) (rowBit j)

theorem cell_eq (i j : Fin 3) :
    (a.cell i j).val = a.image (part (fun x => pureProjection (rowIndex i x)) (rowBit j)) := by
  change part (a.row i) (rowBit j) = _
  unfold part
  rw [image, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

theorem conditions {P : Effect}
    (hp : P * (a.cell 0 0).val = 0) (ha : (a.cell 0 0).val * P = 0)
    (hs : P + (a.cell 0 0).val = a.support.val) :
    SignMeasurements.Square P (a.cell 0 0).val (a.cell 0 1).val (a.cell 0 2).val
      (a.cell 1 0).val (a.cell 1 1).val (a.cell 1 2).val
      (a.cell 2 0).val (a.cell 2 1).val (a.cell 2 2).val a.support.val :=
  Projection.square_of_contexts a.square hp ha hs

end IsometricSquare

end B0189.Incidence.MeasurementRow

end
