module

public import B0189.Incidence.Involution

@[expose] public section

namespace B0189.Incidence

variable {R : Type} [Ring R] {K A B C : R}

def extend (K A : R) := A + (1 - K)

theorem extend_mul (hk : K * K = K) (ha : IsCoordinate K A) (hb : IsCoordinate K B) :
    extend K A * extend K B = extend K (A * B) := by
  have he : (1 - K) * (1 - K) = 1 - K := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hk, sub_self, sub_zero]
  rw [extend, extend, extend, add_mul, mul_add, mul_add, he, mul_sub, mul_one,
    ha.right, sub_self, sub_mul, one_mul, hb.left, sub_self, add_zero, zero_add]

theorem extend_square (hk : K * K = K) (ha : IsCoordinate K A) (h : A * A = K) :
    extend K A * extend K A = 1 := by
  rw [extend_mul hk ha ha, h, extend]
  abel

theorem extend_triple (hk : K * K = K) (ha : IsCoordinate K A)
    (hb : IsCoordinate K B) (hc : IsCoordinate K C) :
    extend K A * extend K B * extend K C = extend K (A * B * C) := by
  rw [extend_mul hk ha hb, extend_mul hk (ha.mul hb) hc]

theorem extend_comm (hk : K * K = K) (ha : IsCoordinate K A)
    (hb : IsCoordinate K B) (h : A * B = B * A) :
    extend K A * extend K B = extend K B * extend K A := by
  rw [extend_mul hk ha hb, extend_mul hk hb ha, h]

theorem extend_sign (K A : R) : extend K (K - 2 * A) = 1 - 2 * A := by
  unfold extend
  abel

theorem extend_unit (K : R) : extend K K = 1 := by unfold extend; abel

theorem extend_outside (hk : K * K = K) (ha : IsCoordinate K A)
    (hb : IsCoordinate K B) (h : (K + A) * B = K + A) :
    (1 + extend K A) * extend K B = 1 + extend K A := by
  have he := extend_mul hk ha hb
  rw [add_mul, one_mul, he, extend, extend, extend]
  rw [add_mul, hb.left] at h
  have hh : A * B = K + A - B := by rw [← h]; abel
  rw [hh]
  abel

theorem sign_coordinate (hk : K * K = K) (ha : IsCoordinate K A) :
    IsCoordinate K (K - 2 * A) := by
  rw [two_mul]
  exact (IsCoordinate.mk hk hk).sub (ha.add ha)

end B0189.Incidence
