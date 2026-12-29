module

public import B0189.Incidence.TetrahedronMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Matrix Length

def quadraticUnit : ℂ := 3 + 2 * (Real.sqrt 2 : ℂ)

theorem quadraticUnit_eq : quadraticUnit * quadraticUnit + 1 = 6 * quadraticUnit := by
  have he : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold quadraticUnit
  linear_combination 4 * he

def columns := constantOffDiagonal (2 * quadraticUnit - 13) 1

def rows := constantOffDiagonal (2 * (6 - quadraticUnit) - 13) 1

def dualColumns := columns * inverseGram

def dualRows := inverseGram * rows

theorem rows_columns : rows * columns = constantOffDiagonal 20 (-12) :=
  constantOffDiagonal_gram quadraticUnit_eq

theorem dualRows_columns : dualRows * columns = 1 := by
  rw [dualRows, Matrix.mul_assoc, rows_columns, inverseGram_mul]

theorem rows_dualColumns : rows * dualColumns = 1 := by
  rw [dualColumns, ← Matrix.mul_assoc, rows_columns, inverseGram, Matrix.mul_smul,
    constantOffDiagonal_inverse]
  ext i j
  simp only [Matrix.smul_apply, constantOffDiagonal, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  split <;> norm_num

theorem dualRows_dualColumns : dualRows * dualColumns = inverseGram := by
  rw [dualColumns, ← Matrix.mul_assoc, dualRows_columns, Matrix.one_mul]

namespace MeasurementRow

def extendZero (x : Fin 4 → ℂ) : Vector := Fin.snoc x 0

theorem extendZero_dot (x y : Fin 4 → ℂ) :
    extendZero x ⬝ᵥ extendZero y = x ⬝ᵥ y := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [extendZero, Fin.snoc_last, Fin.snoc_castSucc, zero_mul, add_zero, dotProduct]

def fromRow (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : Vector := extendZero (A i)

def fromColumn (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : Vector :=
  extendZero fun j => A j i

theorem pairing (A B : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    fromRow A i ⬝ᵥ fromColumn B j = (A * B) i j := by
  rw [fromRow, fromColumn, extendZero_dot]
  rfl

theorem dual_nonzero (i : Fin 4) : fromRow dualRows i ⬝ᵥ fromColumn dualColumns i ≠ 0 := by
  rw [pairing, dualRows_dualColumns]
  norm_num [inverseGram, constantOffDiagonal]

def exceptional := tetrahedron (fromRow dualRows) (fromColumn dualColumns) dual_nonzero

theorem exceptional_four : exceptional.FourOutcomes :=
  tetrahedron_four _ _ _

theorem exceptional_fifth : (axis 4).Disjoint exceptional := by
  apply disjoint_axis
  intro i
  change fromRow dualRows i (Fin.last 4) = 0 ∧ fromColumn dualColumns i (Fin.last 4) = 0
  simp only [fromRow, fromColumn, extendZero, Fin.snoc_last, and_self]

end MeasurementRow

end B0189.Incidence

end
