module

public import B0189.Incidence.Coordinates

@[expose] public section

namespace B0189.Incidence

variable {R : Type} [Ring R] {K A B X Y P : R} {d : IdempotentDimension R}

theorem IsCoordinate.add (a : IsCoordinate K X) (b : IsCoordinate K Y) :
    IsCoordinate K (X + Y) :=
  ⟨by rw [mul_add, a.left, b.left], by rw [add_mul, a.right, b.right]⟩

theorem IsCoordinate.mul (a : IsCoordinate K X) (b : IsCoordinate K Y) :
    IsCoordinate K (X * Y) :=
  ⟨by rw [← mul_assoc, a.left], by rw [mul_assoc, b.right]⟩

theorem IsCoordinate.zero (K : R) : IsCoordinate K 0 := ⟨mul_zero _, zero_mul _⟩

namespace Axes

variable (f : Axes R K)

include f in
theorem kk : K * K = K := by
  calc
    K * K = f.a * f.x * K := by rw [f.ax]
    _ = K := by rw [mul_assoc, f.xk, f.ax]

include f in
theorem unit : IsCoordinate K K := ⟨f.kk, f.kk⟩

def affine (X Y : R) : R := f.x * X + f.y * Y + f.z

def direction (X : R) : R := f.x * X - f.y

theorem affine_mul (hx : IsCoordinate K X) (hy : IsCoordinate K Y) :
    f.affine X Y * K = f.affine X Y := by
  rw [affine, add_mul, add_mul, f.zk, mul_assoc, mul_assoc, hx.right, hy.right]

theorem total_affine : f.total * f.affine X Y = f.affine X Y := by
  rw [affine, mul_add, mul_add, ← mul_assoc, ← mul_assoc, f.total_x, f.total_y, f.total_z]

theorem first_affine (hx : IsCoordinate K X) : f.a * f.affine X Y = X := by
  rw [affine, mul_add, mul_add, ← mul_assoc, ← mul_assoc, f.ax, f.ay, f.az, hx.left]
  simp

theorem second_affine (hy : IsCoordinate K Y) : f.b * f.affine X Y = Y := by
  rw [affine, mul_add, mul_add, ← mul_assoc, ← mul_assoc, f.bx, f.by', f.bz, hy.left]
  simp

theorem third_affine : f.c * f.affine X Y = K := by
  rw [affine, mul_add, mul_add, ← mul_assoc, ← mul_assoc, f.cx, f.cy, f.cz]
  simp

theorem direction_mul (hx : IsCoordinate K X) :
    f.direction X * K = f.direction X := by
  rw [direction, sub_mul, f.yk, mul_assoc, hx.right]

theorem total_direction : f.total * f.direction X = f.direction X := by
  rw [direction, mul_sub, ← mul_assoc, f.total_x, f.total_y]

theorem first_direction (hx : IsCoordinate K X) : f.a * f.direction X = X := by
  rw [direction, mul_sub, ← mul_assoc, f.ax, f.ay, hx.left, sub_zero]

theorem second_direction : f.b * f.direction X = -K := by
  rw [direction, mul_sub, ← mul_assoc, f.bx, f.by', zero_mul, zero_sub]

theorem third_direction : f.c * f.direction X = 0 := by
  rw [direction, mul_sub, ← mul_assoc, f.cx, f.cy, zero_mul, sub_zero]

structure Collinear (f : Axes R K) (d : IdempotentDimension R) (A B P : R) : Prop where
  support : f.total * P = P
  line : ∃ N, IsLine d K f.total N ∧ N * A = 0 ∧ N * B = 0 ∧ N * P = 0

theorem Collinear.of_product {f : Axes R K} {M N : R} (h : f.Collinear d M N P)
    (ha : M * A = A) (hb : N * B = B) : f.Collinear d A B P := by
  obtain ⟨W, hw, hwm, hwn, hwp⟩ := h.line
  exact ⟨h.support, W, hw, by rw [← ha, ← mul_assoc, hwm, zero_mul],
    by rw [← hb, ← mul_assoc, hwn, zero_mul], hwp⟩

theorem Collinear.span {f : Axes R K} {U V : R} (h : f.Collinear d A B P)
    (ha : A * K = A) (hb : B * K = B) (hu : U * A = K) (hv : V * B = K)
    (hz : V * A = 0) (hta : f.total * A = A) (htb : f.total * B = B) :
    ∃ u v, A * u + B * v = P := by
  obtain ⟨N, hn, hna, hnb, hnp⟩ := h.line
  exact hn.span f.idempotent (f.dimension d) ha hb hu hv hz hta htb h.support hna hnb hnp

theorem contains_affine (hp : IsPoint d K P) (hs : f.total * P = P)
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (ha : f.a * P = X * (f.c * P)) (hb : f.b * P = Y * (f.c * P)) :
    P * f.affine X Y = f.affine X Y := by
  apply hp.contains (f.affine_mul hx hy) f.third_affine
  refine ⟨f.c * P, ?_⟩
  rw [affine, add_mul, add_mul, mul_assoc, mul_assoc, ← ha, ← hb,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  exact hs

end Axes

end B0189.Incidence
