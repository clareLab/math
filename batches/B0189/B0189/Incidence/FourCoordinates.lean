module

public import B0189.Incidence.Support
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0189.Incidence

open Matrix

variable {R : Type} [Ring R] {K : R}

structure FourCoordinates (R : Type) [Ring R] (K : R) where
  x : Fin 4 → R
  y : Fin 4 → R
  e : R
  p : R
  xk : ∀ i, x i * K = x i
  ky : ∀ i, K * y i = y i
  ek : e * K = e
  kp : K * p = p
  yx : ∀ i j, y i * x j = if i = j then K else 0
  pe : p * e = K
  px : ∀ j, p * x j = 0
  ye : ∀ i, y i * e = 0
  total : (∑ i, x i * y i) + e * p = 1

namespace FourCoordinates

variable (f : FourCoordinates R K)

def column (A : R) (i : Fin 4) := (∑ j, f.x j) + f.x i * A

def row (B : R) (i : Fin 4) := (∑ j, f.y j) + B * f.y i

include f in
theorem kk : K * K = K := by
  calc
    K * K = f.p * f.e * K := by rw [f.pe]
    _ = K := by rw [mul_assoc, f.ek, f.pe]

theorem column_entry (A : R) (ha : IsCoordinate K A) (i j : Fin 4) :
    f.y j * f.column A i = K + if i = j then A else 0 := by
  simp only [column, mul_add, Finset.mul_sum, ← mul_assoc, f.yx, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst j
    simp [ha.left]
  · simp [h, Ne.symm h]

theorem row_entry (B : R) (hb : IsCoordinate K B) (i j : Fin 4) :
    f.row B i * f.x j = K + if i = j then B else 0 := by
  simp only [row, add_mul, Finset.sum_mul, mul_assoc, f.yx, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split <;> simp [hb.right]

theorem column_form (A Z : R) (i k : Fin 4)
    (h : ∀ j, f.y j * Z = f.y k * Z + if i = j then A * (f.y k * Z) else 0) :
    Z = f.column A i * (f.y k * Z) + f.e * (f.p * Z) := by
  calc
    Z = ((∑ j, f.x j * f.y j) + f.e * f.p) * Z := by rw [f.total, one_mul]
    _ = _ := by
      rw [add_mul, Finset.sum_mul, mul_assoc f.e]
      simp_rw [mul_assoc (f.x _) (f.y _) Z]
      conv_lhs => lhs; arg 2; ext j; rw [h j]
      simp only [add_mul, Finset.sum_mul, mul_assoc, mul_add, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, column]

theorem row_form (B Z : R) (i k : Fin 4)
    (h : ∀ j, Z * f.x j = Z * f.x k + if i = j then Z * f.x k * B else 0) :
    Z = Z * f.x k * f.row B i + Z * f.e * f.p := by
  calc
    Z = Z * ((∑ j, f.x j * f.y j) + f.e * f.p) := by rw [f.total, mul_one]
    _ = _ := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc Z f.e]
      simp_rw [← mul_assoc Z (f.x _) (f.y _)]
      conv_lhs => lhs; arg 2; ext j; rw [h j]
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, row]

end FourCoordinates

end B0189.Incidence

end
