module

public import B0189.Incidence.BinaryMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix

def transverse (j k : Fin 5) (a : ℂ) : Vector := basis j - a • basis k

def direction (j k : Fin 5) (a : ℂ) : Vector := a • basis j + basis k

theorem transverse_left (j k : Fin 5) (a : ℂ) (v : Vector) :
    transverse j k a ⬝ᵥ v = v j - a * v k := by
  rw [transverse, sub_dotProduct, smul_dotProduct, basis_left, basis_left, smul_eq_mul]

theorem transverse_right (j k : Fin 5) (a : ℂ) (v : Vector) :
    v ⬝ᵥ transverse j k a = v j - a * v k := by
  rw [transverse, dotProduct_sub, dotProduct_smul, basis_right, basis_right, smul_eq_mul]

theorem transverse_pairing {j k : Fin 5} (h : j ≠ k) (a b : ℂ) :
    transverse j k a ⬝ᵥ transverse j k b = 1 + a * b := by
  rw [transverse_left]
  simp [transverse, basis, h, h.symm]

theorem coefficient_nonzero (i j : Fin 4) : 1 + columns j i * rows i j ≠ 0 := by
  by_cases h : i = j
  · subst j
    simp only [columns, rows, constantOffDiagonal, Matrix.of_apply, ite_true]
    have he : 1 + (2 * quadraticUnit - 13) * (2 * (6 - quadraticUnit) - 13) = 18 := by
      linear_combination -4 * quadraticUnit_eq
    rw [he]
    norm_num
  · norm_num [columns, rows, constantOffDiagonal, h, Ne.symm h]

def normal (i j k : Fin 4) (h : j ≠ k) : MeasurementRow :=
  deterministic (transverse j.castSucc k.castSucc (columns j i))
    (transverse j.castSucc k.castSucc (rows i j))
    (by rw [transverse_pairing (by simpa using h)]; exact coefficient_nonzero i j)

theorem normal_neighbour (i j k : Fin 4) (h : j ≠ k) (hi : i ≠ k) :
    (normal i j k h).Disjoint (neighbour i) := by
  intro u v _
  change Fin 2 at v
  fin_cases v
  · change transverse j.castSucc k.castSucc (columns j i) ⬝ᵥ basis 4 = 0 ∧
      basis 4 ⬝ᵥ transverse j.castSucc k.castSucc (rows i j) = 0
    rw [transverse_left, transverse_right]
    change basis (Fin.last 4) _ - _ * basis (Fin.last 4) _ = 0 ∧
      basis (Fin.last 4) _ - _ * basis (Fin.last 4) _ = 0
    simp only [basis, ite_eq_right (Fin.castSucc_lt_last j).ne',
      ite_eq_right (Fin.castSucc_lt_last k).ne', mul_zero, sub_zero, and_self]
  · change transverse j.castSucc k.castSucc (columns j i) ⬝ᵥ fromColumn columns i = 0 ∧
      fromRow rows i ⬝ᵥ transverse j.castSucc k.castSucc (rows i j) = 0
    rw [transverse_left, transverse_right]
    simp only [fromColumn, fromRow, extendZero, Fin.snoc_castSucc]
    simp [columns, rows, constantOffDiagonal, hi, hi.symm]

theorem normal_direction (i j k : Fin 4) (h : j ≠ k) (t : MeasurementRow)
    (hx : ∀ l, t.X l = direction j.castSucc k.castSucc (rows i j))
    (hy : ∀ l, t.Y l = direction j.castSucc k.castSucc (columns j i)) :
    (normal i j k h).Disjoint t := by
  intro u v _
  change transverse j.castSucc k.castSucc (columns j i) ⬝ᵥ t.Y v = 0 ∧
    t.X v ⬝ᵥ transverse j.castSucc k.castSucc (rows i j) = 0
  rw [transverse_left, transverse_right, hx, hy]
  simp [direction, basis, h, h.symm]

end B0189.Incidence.MeasurementRow

end
