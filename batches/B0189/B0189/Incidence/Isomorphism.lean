module

public import B0189.Incidence.Dual
public import B0189.MagicSquare.Clique

@[expose] public section

namespace B0189

open Incidence MagicSquare

variable {R : Type} [Ring R] {K P Q S X Y : R}

theorem MagicSquare.IsGraphIdempotent.pair [Algebra ℂ R] (h : IsGraphIdempotent P Q S X Y)
    (hq : Q * Q = Q) (hz : Q * P = 0) (hw : P * Q = 0) : IsPair S (X + Q) (Y + Q) := by
  have hx : Q * X = 0 := by rw [← h.left, ← mul_assoc, hz, zero_mul]
  have hy : Y * Q = 0 := by rw [← h.inverse_right, mul_assoc, hw, mul_zero]
  have he : (Y + Q) * (X + Q) = Q + Q := by
    rw [add_mul, mul_add, mul_add, h.inverse_mul, hy, hx, hq, add_zero, zero_add]
  constructor
  · apply eq_of_add_self_eq
    rw [← add_mul, ← h.factor, mul_assoc, he, mul_add, add_mul, h.right, hq]
  · apply eq_of_add_self_eq
    rw [← mul_add, ← h.factor, ← mul_assoc, he, add_mul, mul_add, h.inverse_left, hq]

namespace Incidence.Axes

variable (f : Axes R K)

theorem graph [Algebra ℂ R] (hf : f.Normalized)
    (h : IsGraphIdempotent (f.x * f.a) (f.z * f.c) S X Y) :
    ∃ A B, IsCoordinate K A ∧ IsCoordinate K B ∧ A * B = K ∧ B * A = K ∧
      IsPair S (f.affine A 0) (f.row B 0) := by
  have hz : f.z * f.c * (f.x * f.a) = 0 := by
    rw [← mul_assoc, mul_assoc f.z, f.cx, mul_zero, zero_mul]
  have hq : f.z * f.c * (f.z * f.c) = f.z * f.c := by
    rw [← mul_assoc, mul_assoc f.z, f.cz, f.zk]
  have hp := h.pair hq hz (by rw [← mul_assoc, mul_assoc f.x, f.az, mul_zero, zero_mul])
  let A := f.a * X * f.z
  let B := f.c * Y * f.x
  refine ⟨A, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold A
    rw [← mul_assoc, ← mul_assoc, hf.ka]
  · unfold A
    rw [mul_assoc, f.zk]
  · unfold B
    rw [← mul_assoc, ← mul_assoc, hf.kc]
  · unfold B
    rw [mul_assoc, f.xk]
  · unfold A B
    rw [← mul_assoc, ← mul_assoc, mul_assoc (f.a * X) f.z, mul_assoc f.a X,
      h.right, mul_assoc f.a X, h.mul, ← mul_assoc f.a, f.ax, hf.ka, f.ax]
  · unfold A B
    rw [← mul_assoc, ← mul_assoc, mul_assoc (f.c * Y) f.x, mul_assoc f.c Y,
      h.inverse_right, mul_assoc f.c Y, h.inverse_mul, ← mul_assoc f.c, f.cz, hf.kc, f.cz]
  · have ha : f.affine A 0 = (X + f.z * f.c) * f.z := by
      unfold affine A
      rw [mul_zero, add_zero, ← mul_assoc, ← mul_assoc, h.left, add_mul,
        mul_assoc f.z, f.cz, f.zk]
    have hb : f.row B 0 = f.c * (Y + f.z * f.c) := by
      unfold row B
      rw [zero_mul, add_zero, mul_assoc (f.c * Y), mul_assoc f.c Y, h.inverse_right,
        mul_add, ← mul_assoc f.c f.z, f.cz, hf.kc]
    rw [ha, hb]
    exact ⟨by rw [← mul_assoc, hp.column], by rw [mul_assoc, hp.row]⟩

end Incidence.Axes

end B0189
