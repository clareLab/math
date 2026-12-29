module

public import B0189.Incidence.Coordinates

@[expose] public section

namespace B0189.Incidence.Axes

variable {R : Type} [Ring R] {K A U P N : R} {d : IdempotentDimension R} (f : Axes R K)

theorem transport (h : IsLine d K f.total N) (hp : IsPoint d K P)
    (ha : A * K = A) (hu : U * A = K) (hta : f.total * A = A)
    (hc : f.c * A = 0) (htp : f.total * P = P) (hap : f.a * P = 0)
    (hna : N * A = 0) (hnx : N * (f.x - f.z) = 0) (hnp : N * P = 0) :
    P * (A - (f.x - f.z) * (f.a * A)) = A - (f.x - f.z) * (f.a * A) := by
  let B := f.x - f.z
  have hb : B * K = B := by rw [show B = _ from rfl, sub_mul, f.xk, f.zk]
  have hv : -f.c * B = K := by simp [B, neg_mul, mul_sub, f.cx, f.cz]
  have hav : f.a * B = K := by simp [B, mul_sub, f.ax, f.az]
  have htb : f.total * B = B := by rw [show B = _ from rfl, mul_sub, f.total_x, f.total_z]
  obtain ⟨u, v, he⟩ := h.span f.idempotent (f.dimension d) ha hb hu hv
    (by rw [neg_mul, hc, neg_zero]) hta htb htp hna hnx hnp
  let C := A - B * (f.a * A)
  have hc' : C * K = C := by
    unfold C
    rw [sub_mul, ha, mul_assoc B, mul_assoc f.a, ha]
  have hca : C - B * (-f.c * C) = A := by
    have hh : -f.c * C = -(K * (f.a * A)) := by
      unfold C
      rw [mul_sub, ← mul_assoc (-f.c), hv, neg_mul, hc, neg_zero, zero_sub]
    rw [hh, mul_neg, ← mul_assoc B K, hb, sub_neg_eq_add, sub_add_cancel]
  have hr : (U - U * B * -f.c) * C = K := by
    rw [sub_mul, mul_assoc _ (-f.c), mul_assoc U, ← mul_sub, hca, hu]
  apply hp.contains hc' hr
  have hzero := congrArg (fun x => f.a * x) he
  rw [mul_add, ← mul_assoc f.a B, hav, hap] at hzero
  have hv' : B * v = -(B * (f.a * (A * u))) := by
    rw [eq_neg_iff_add_eq_zero.mpr hzero, mul_neg, ← mul_assoc B K, hb, neg_neg]
  refine ⟨u, ?_⟩
  rw [hv'] at he
  unfold C
  rw [sub_mul, mul_assoc B, mul_assoc f.a, sub_eq_add_neg, he]

theorem transport_pair {X Y : R} (h : IsLine d K f.total N) (hp : IsPoint d K P)
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hu : U * (f.x * X + f.y * Y) = K) (htp : f.total * P = P) (hap : f.a * P = 0)
    (hna : N * (f.x * X + f.y * Y) = 0) (hnx : N * (f.x - f.z) = 0)
    (hnp : N * P = 0) : P * (f.z * X + f.y * Y) = f.z * X + f.y * Y := by
  have he := f.transport h hp
    (by rw [add_mul, mul_assoc, mul_assoc, hx.right, hy.right]) hu
    (by rw [mul_add, ← mul_assoc, ← mul_assoc, f.total_x, f.total_y])
    (by rw [mul_add, ← mul_assoc, ← mul_assoc, f.cx, f.cy, zero_mul, zero_mul, add_zero])
    htp hap hna hnx hnp
  rw [mul_add f.a, ← mul_assoc f.a, ← mul_assoc f.a, f.ax, f.ay, zero_mul, add_zero,
    hx.left, sub_mul] at he
  rwa [show f.x * X + f.y * Y - (f.x * X - f.z * X) = f.z * X + f.y * Y by abel] at he

end B0189.Incidence.Axes
