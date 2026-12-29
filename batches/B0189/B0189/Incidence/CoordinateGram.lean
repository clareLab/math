module

public import B0189.Incidence.FourCoordinates

@[expose] public section

namespace B0189.Incidence.FourCoordinates

open Matrix

variable {R : Type} [Ring R] {K A B : R} (f : FourCoordinates R K)

theorem column_right (ha : IsCoordinate K A) (i : Fin 4) :
    f.column A i * K = f.column A i := by
  simp [column, add_mul, Finset.sum_mul, f.xk, mul_assoc, ha.right]

theorem row_left (hb : IsCoordinate K B) (i : Fin 4) :
    K * f.row B i = f.row B i := by
  simp [row, mul_add, Finset.mul_sum, f.ky, ← mul_assoc, hb.left]

theorem column_zero (A : R) (i : Fin 4) : f.p * f.column A i = 0 := by
  simp [column, mul_add, Finset.mul_sum, ← mul_assoc, f.px]

theorem row_zero (B : R) (i : Fin 4) : f.row B i * f.e = 0 := by
  simp [row, add_mul, Finset.sum_mul, mul_assoc, f.ye]

variable [Algebra ℂ R]

theorem gram (ha : IsCoordinate K A) (hb : IsCoordinate K B)
    (hs : A + B = (-16 : ℂ) • K) (hm : B * A = (32 : ℂ) • K) (i j : Fin 4) :
    f.row B i * f.column A j = constantOffDiagonal (20 : ℂ) (-12) i j • K := by
  have ht : (∑ l, f.y l) * f.column A j = (4 : ℂ) • K + A := by
    simp only [Finset.sum_mul, f.column_entry A ha, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ 4 K]
    norm_num
  rw [row, add_mul, ht, mul_assoc, f.column_entry A ha, mul_add, hb.right,
    constantOffDiagonal, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, hm, eq_sub_of_add_eq hs]
    module
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero, eq_sub_of_add_eq hs]
    module

include f in
theorem quadratic {U : R} (hu : IsCoordinate K U) (h : U * U + K = (6 : ℂ) • U) :
    let a := (2 : ℂ) • U - (14 : ℂ) • K
    let b := (-2 : ℂ) • U - (2 : ℂ) • K
    IsCoordinate K a ∧ IsCoordinate K b ∧ a + b = (-16 : ℂ) • K ∧ b * a = (32 : ℂ) • K := by
  have hcoord (x y : ℂ) : IsCoordinate K (x • U - y • K) := by
    constructor <;> simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, f.kk,
      hu.left, hu.right]
  refine ⟨hcoord _ _, hcoord _ _, by module, ?_⟩
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hu.right, hu.left,
    f.kk, eq_sub_of_add_eq h]
  module

end B0189.Incidence.FourCoordinates

end
