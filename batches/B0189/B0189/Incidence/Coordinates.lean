module

public import B0189.Incidence.Line

@[expose] public section

namespace B0189.Incidence

variable {R : Type} [Ring R] {d : IdempotentDimension R} {K T N P : R}

structure IsPoint (d : IdempotentDimension R) (K P : R) : Prop where
  idempotent : P * P = P
  dimension : d.dim P = d.dim K

structure IsLine (d : IdempotentDimension R) (K T N : R) : Prop extends IsPoint d K N where
  left : T * N = N
  right : N * T = N

structure IsCoordinate (K A : R) : Prop where
  left : K * A = A
  right : A * K = A

structure Axes (R : Type) [Ring R] (K : R) where
  x : R
  y : R
  z : R
  a : R
  b : R
  c : R
  xk : x * K = x
  yk : y * K = y
  zk : z * K = z
  ax : a * x = K
  ay : a * y = 0
  az : a * z = 0
  bx : b * x = 0
  by' : b * y = K
  bz : b * z = 0
  cx : c * x = 0
  cy : c * y = 0
  cz : c * z = K

theorem IsPoint.contains (h : IsPoint d K P) {A U : R}
    (ha : A * K = A) (hu : U * A = K) (hm : ∃ w, A * w = P) : P * A = A := by
  apply d.image_of_factorization h.idempotent ha hu h.dimension
  obtain ⟨w, hw⟩ := hm
  rw [← hw, ← mul_assoc, mul_assoc A U A, hu, ha]

theorem IsLine.span (h : IsLine d K T N) {A B U V : R}
    (ht : T * T = T) (hd : d.dim T = 3 * d.dim K)
    (ha : A * K = A) (hb : B * K = B) (hu : U * A = K) (hv : V * B = K)
    (hv' : V * A = 0) (hta : T * A = A) (htb : T * B = B) (htp : T * P = P)
    (hna : N * A = 0) (hnb : N * B = 0) (hnp : N * P = 0) :
    ∃ u v, A * u + B * v = P := by
  have ha' : (U - U * B * V) * A = K := by rw [sub_mul, hu, mul_assoc, hv', mul_zero, sub_zero]
  have hb' : (U - U * B * V) * B = 0 := by
    rw [sub_mul, mul_assoc _ V, hv, mul_assoc, hb, sub_self]
  exact ⟨_, _, d.collinear ha hb ha' hv hb' hv' ht h.idempotent h.left h.right
    hta htb htp hna hnb hnp hd h.dimension⟩

namespace Axes

variable (f : Axes R K)

def total : R := f.x * f.a + f.y * f.b + f.z * f.c

theorem total_x : f.total * f.x = f.x := by
  simp [total, add_mul, mul_assoc, f.ax, f.bx, f.cx, f.xk]

theorem total_y : f.total * f.y = f.y := by
  simp [total, add_mul, mul_assoc, f.ay, f.by', f.cy, f.yk]

theorem total_z : f.total * f.z = f.z := by
  simp [total, add_mul, mul_assoc, f.az, f.bz, f.cz, f.zk]

theorem idempotent : f.total * f.total = f.total := by
  conv_lhs => rhs; unfold total
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, f.total_x, f.total_y, f.total_z]
  rfl

theorem dimension (d : IdempotentDimension R) : d.dim f.total = 3 * d.dim K := by
  have hx : f.x * f.a * f.x = f.x := by rw [mul_assoc, f.ax, f.xk]
  have hy : f.y * f.b * f.y = f.y := by rw [mul_assoc, f.by', f.yk]
  have hz : f.z * f.c * f.z = f.z := by rw [mul_assoc, f.cz, f.zk]
  have hp : f.x * f.a * (f.x * f.a) = f.x * f.a := by rw [← mul_assoc, hx]
  have hq : f.y * f.b * (f.y * f.b) = f.y * f.b := by rw [← mul_assoc, hy]
  have hr : f.z * f.c * (f.z * f.c) = f.z * f.c := by rw [← mul_assoc, hz]
  have h1 : f.x * f.a * (f.y * f.b) = 0 := by simp [mul_assoc, ← mul_assoc f.a, f.ay]
  have h2 : f.y * f.b * (f.x * f.a) = 0 := by simp [mul_assoc, ← mul_assoc f.b, f.bx]
  have hs : (f.x * f.a + f.y * f.b) * (f.x * f.a + f.y * f.b) =
      f.x * f.a + f.y * f.b := by rw [add_mul, mul_add, mul_add, hp, hq, h1, h2, add_zero, zero_add]
  have h3 : (f.x * f.a + f.y * f.b) * (f.z * f.c) = 0 := by
    rw [add_mul, ← mul_assoc, ← mul_assoc, mul_assoc f.x, mul_assoc f.y, f.az, f.bz]
    simp
  have h4 : f.z * f.c * (f.x * f.a + f.y * f.b) = 0 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_assoc f.z f.c f.x, mul_assoc f.z f.c f.y,
      f.cx, f.cy]
    simp
  rw [total, d.add hs hr h3 h4, d.add hp hq h1 h2, d.cyclic hx, d.cyclic hy,
    d.cyclic hz, f.ax, f.by', f.cz]
  linarith

end Axes

end B0189.Incidence
