module

public import B0189.Incidence.Frame

@[expose] public section

namespace B0189.Incidence.Axes

variable {R : Type} [Ring R] {K P Q U V : R} {d : IdempotentDimension R} (f : Axes R K)

theorem diagonal_column (hp : IsPoint d K P) (hs : f.total * P = P)
    (hy : (f.a - f.b) * P = 0) (hz : (f.a - f.c) * P = 0) :
    P * (f.x + f.y + f.z) = f.x + f.y + f.z := by
  apply hp.contains (U := f.a)
  · rw [add_mul, add_mul, f.xk, f.yk, f.zk]
  · rw [mul_add, mul_add, f.ax, f.ay, f.az, add_zero, add_zero]
  · rw [sub_mul, sub_eq_zero] at hy hz
    refine ⟨f.a * P, ?_⟩
    rw [total, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, ← hy, ← hz] at hs
    rwa [add_mul, add_mul]

theorem diagonal (hp : IsPoint d K P) (hl : f.total * P = P) (hr : P * f.total = P)
    (hy : (f.a - f.b) * P = 0) (hz : (f.a - f.c) * P = 0)
    (hy' : P * (f.x - f.y) = 0) (hz' : P * (f.x - f.z) = 0) :
    P + P + P = (f.x + f.y + f.z) * (f.a + f.b + f.c) := by
  have he := f.diagonal_column hp hl hy hz
  rw [mul_sub, sub_eq_zero] at hy' hz'
  rw [mul_add, mul_add, ← hy', ← hz'] at he
  rw [total, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hy', ← hz',
    ← mul_add, ← mul_add] at hr
  rw [← he, add_mul, add_mul, hr]

theorem diagonal_of_orthogonal {M N : R} (hp : IsPoint d K P)
    (hl : f.total * P = P) (hr : P * f.total = P)
    (hm : IsPair M (f.x - f.y) (f.a - f.b)) (hn : IsPair N (f.x - f.z) (f.a - f.c))
    (hmp : M * P = 0) (hnp : N * P = 0) (hpm : P * M = 0) (hpn : P * N = 0) :
    P + P + P = (f.x + f.y + f.z) * (f.a + f.b + f.c) :=
  f.diagonal hp hl hr
    (by rw [← hm.row, mul_assoc, hmp, mul_zero]) (by rw [← hn.row, mul_assoc, hnp, mul_zero])
    (by rw [← hm.column, ← mul_assoc, hpm, zero_mul])
    (by rw [← hn.column, ← mul_assoc, hpn, zero_mul])

theorem third_isomorphism (hp : P * (f.x + f.y + f.z) = f.x + f.y + f.z)
    (h : MagicSquare.IsGraphIdempotent (f.y * f.b) (f.z * f.c) Q U V)
    (hz : Q * P = 0) : U = -(f.y * f.c) ∧ V = -(f.z * f.b) := by
  have h1 : f.z * f.c * (f.z * f.c) = f.z * f.c := by
    rw [← mul_assoc, mul_assoc f.z, f.cz, f.zk]
  have h2 : f.z * f.c * (f.y * f.b) = 0 := by
    rw [← mul_assoc, mul_assoc f.z, f.cy, mul_zero, zero_mul]
  have he : (V + f.z * f.c) * (f.x + f.y + f.z) = 0 := by
    have hh := congrArg (fun t => t * (f.x + f.y + f.z)) h.factor
    rw [mul_assoc, add_mul Q, ← hp, ← mul_assoc Q P, hz, zero_mul, add_zero] at hh
    have ha := congrArg (fun t => f.z * f.c * t) hh
    have hu : f.z * f.c * U = 0 := by rw [← h.left, ← mul_assoc, h2, zero_mul]
    rw [← mul_assoc, mul_add, hu, h1, zero_add, ← mul_assoc, mul_add,
      h.inverse_left, h1, mul_zero] at ha
    rwa [hp] at ha
  have hv : V * f.x = 0 := by
    rw [← h.inverse_right, mul_assoc, mul_assoc f.y, f.bx, mul_zero, mul_zero]
  have hw : V * f.z = 0 := by
    rw [← h.inverse_right, mul_assoc, mul_assoc f.y, f.bz, mul_zero, mul_zero]
  rw [add_mul, mul_add V, mul_add V, hv, hw, zero_add, add_zero,
    mul_assoc f.z, mul_add f.c, mul_add f.c, f.cx, f.cy, f.cz, zero_add, zero_add, f.zk] at he
  have h4 : V = -(f.z * f.b) := by
    have hk := congrArg (fun t => t * f.b) (eq_neg_iff_add_eq_zero.mpr he)
    rwa [mul_assoc, h.inverse_right, neg_mul] at hk
  have h5 : U * f.z = -f.y := by
    have hk := congrArg (fun t => U * t) (eq_neg_iff_add_eq_zero.mpr he)
    rw [← mul_assoc, h.mul, mul_assoc, f.by', f.yk, mul_neg] at hk
    exact neg_eq_iff_eq_neg.mp hk.symm
  have h6 := congrArg (fun t => t * f.c) h5
  rw [mul_assoc, h.right, neg_mul] at h6
  exact ⟨h6, h4⟩

end B0189.Incidence.Axes
