module

public import B0189.Incidence.IsometricSquare

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.IsometricSquare

open Matrix MagicSquare
open scoped Kronecker

def index : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.trans (Equiv.prodComm _ _)

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

theorem index_eq : ⇑index = ![(0, 0), (1, 0), (0, 1), (1, 1)] := by
  funext i
  fin_cases i <;> rfl

def tensor (A : Qubit) : Operator :=
  (A ⊗ₖ (1 : Qubit)).submatrix index index

def second : Qubit := !![0, 0; 0, 1]

def minus : Qubit := !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2]

theorem tensor_apply (A : Qubit) (i j : Fin 4) :
    tensor A i j = A (index i).1 (index j).1 *
      (if (index i).2 = (index j).2 then 1 else 0) := by
  simp [tensor, Matrix.one_apply]

theorem first_cell :
    part (fun x => pureProjection (rowIndex 0 x)) (rowBit 0) = tensor second := by
  have he : part (fun x => pureProjection (rowIndex 0 x)) (rowBit 0) =
      pureProjection (rowIndex 0 (true, true)) + pureProjection (rowIndex 0 (true, false)) := by
    simp [part, rowBit, Fintype.sum_prod_type]
  rw [he]
  ext i j
  rw [tensor_apply, Matrix.add_apply, rowIndex, rowIndex,
    pureProjection_apply, pureProjection_apply]
  fin_cases i <;> fin_cases j <;> norm_num [weight, MagicSquare.coefficient, amplitude,
    second, index_eq]

set_option maxHeartbeats 800000 in
theorem middle_cell :
    part (fun x => pureProjection (rowIndex 1 x)) (rowBit 1) = tensor minus := by
  have he : part (fun x => pureProjection (rowIndex 1 x)) (rowBit 1) =
      pureProjection (rowIndex 1 (true, true)) + pureProjection (rowIndex 1 (false, true)) := by
    simp [part, rowBit, Fintype.sum_prod_type]
  rw [he]
  ext i j
  rw [tensor_apply, Matrix.add_apply, rowIndex, rowIndex,
    pureProjection_apply, pureProjection_apply]
  fin_cases i <;> fin_cases j <;> norm_num [weight, MagicSquare.coefficient, amplitude,
    minus, index_eq]

abbrev Inclusion := Matrix (Fin 3) (Fin 2) ℂ

def extend (U : Inclusion) : Matrix (Fin 6) (Fin 4) ℂ :=
  (U ⊗ₖ (1 : Qubit)).submatrix tensorIndex index

theorem extend_adjoint (U : Inclusion) :
    (extend U)ᴴ = (Uᴴ ⊗ₖ (1 : Qubit)).submatrix index tensorIndex := by
  have he : (extend U)ᴴ = (U ⊗ₖ (1 : Qubit))ᴴ.submatrix index tensorIndex := rfl
  rw [he, conjTranspose_kronecker, conjTranspose_one]

def ofInclusion (U : Inclusion) (h : Uᴴ * U = 1) : IsometricSquare where
  V := extend U
  isometry := by
    rw [extend_adjoint, extend, submatrix_mul_equiv, ← mul_kronecker_mul, h,
      Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

theorem image_tensor (U : Inclusion) (h : Uᴴ * U = 1) (A : Qubit) :
    (ofInclusion U h).image (tensor A) = amplification (U * A * Uᴴ) := by
  change extend U * tensor A * (extend U)ᴴ = _
  rw [extend_adjoint, extend, tensor, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rfl

end B0189.Incidence.MeasurementRow.IsometricSquare

end
