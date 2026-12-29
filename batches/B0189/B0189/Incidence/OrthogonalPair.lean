module

public import B0189.Incidence.PauliProjection

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix IsometricSquare
open scoped Kronecker ComplexOrder

abbrev Column := Matrix (Fin 3) (Fin 1) ℂ

structure UnitColumn where
  vector : Column
  norm : vectorᴴ * vector = 1

namespace UnitColumn

variable (x y : UnitColumn)

def projection : Projection where
  val := amplification (x.vector * x.vectorᴴ)
  positive := ((posSemidef_self_mul_conjTranspose x.vector).kronecker
    PosSemidef.one).submatrix _
  square := by
    rw [amplification_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.vectorᴴ, x.norm,
      Matrix.one_mul]

theorem orthogonal (h : x.vectorᴴ * y.vector = 0) :
    x.projection.val * y.projection.val = 0 := by
  change amplification _ * amplification _ = 0
  rw [amplification_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.vectorᴴ, h,
    Matrix.zero_mul, Matrix.mul_zero, amplification, zero_kronecker]
  rfl

theorem symmetry (h : x.vectorᴴ * y.vector = 0) : y.vectorᴴ * x.vector = 0 := by
  have he := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at he

def inclusion : Inclusion := Matrix.of fun i => ![x.vector i 0, y.vector i 0]

theorem isometry (h : x.vectorᴴ * y.vector = 0) :
    (x.inclusion y)ᴴ * x.inclusion y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun A => A 0 0) x.norm
  · exact congrArg (fun A => A 0 0) h
  · exact congrArg (fun A => A 0 0) (x.symmetry y h)
  · exact congrArg (fun A => A 0 0) y.norm

def square (h : x.vectorᴴ * y.vector = 0) := ofInclusion (x.inclusion y) (x.isometry y h)

theorem first (h : x.vectorᴴ * y.vector = 0) :
    ((x.square y h).cell 0 0).val = y.projection.val := by
  rw [cell_eq, first_cell, square, image_tensor]
  change amplification _ = amplification (y.vector * y.vectorᴴ)
  congr 1
  ext i j
  simp [inclusion, second, Matrix.mul_apply, Fin.sum_univ_succ]

theorem middle (h : x.vectorᴴ * y.vector = 0) :
    ((x.square y h).cell 1 1).val =
      amplification ((1 / 2 : ℂ) • ((x.vector - y.vector) * (x.vector - y.vector)ᴴ)) := by
  rw [cell_eq, middle_cell, square, image_tensor]
  congr 1
  ext i j
  simp [inclusion, minus, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem sum (h : x.vectorᴴ * y.vector = 0) :
    x.projection.val + y.projection.val = (x.square y h).support.val := by
  have he : tensor 1 = 1 := by rw [tensor, one_kronecker_one, submatrix_one_equiv]
  change amplification (x.vector * x.vectorᴴ) + amplification (y.vector * y.vectorᴴ) =
    (x.square y h).image 1
  rw [← he, square, image_tensor, Matrix.mul_one]
  have hu : x.inclusion y * (x.inclusion y)ᴴ = x.vector * x.vectorᴴ + y.vector * y.vectorᴴ := by
    ext i j
    simp [inclusion, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hu, amplification, amplification, amplification, add_kronecker]
  rfl

theorem conditions (h : x.vectorᴴ * y.vector = 0) :
    let a := x.square y h
    SignMeasurements.Square x.projection.val y.projection.val
      (a.cell 0 1).val (a.cell 0 2).val (a.cell 1 0).val (a.cell 1 1).val
      (a.cell 1 2).val (a.cell 2 0).val (a.cell 2 1).val (a.cell 2 2).val a.support.val := by
  dsimp only
  have e := (x.square y h).conditions (P := x.projection.val)
    (by rw [x.first y h]; exact x.orthogonal y h)
    (by rw [x.first y h]; exact y.orthogonal x (x.symmetry y h))
    (by rw [x.first y h, x.sum y h])
  rwa [x.first y h] at e

end UnitColumn

end B0189.Incidence.MeasurementRow

end
