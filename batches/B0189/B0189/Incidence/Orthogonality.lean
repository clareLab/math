module

public import B0189.Incidence.Equations

@[expose] public section

namespace B0189.Incidence.Axes

open MulOpposite

variable {R : Type} [Ring R] {K P Q X Y : R} {d : IdempotentDimension R} (f : Axes R K)

theorem kernel (hy : IsCoordinate K Y) (hp : IsPoint d K P)
    (ht : (f.x * f.a + f.y * f.b) * P = P) (hz : (Y * f.a + f.b) * P = 0) :
    P * (f.x - f.y * Y) = f.x - f.y * Y := by
  have ha : f.a * (f.x - f.y * Y) = K := by
    rw [mul_sub, ← mul_assoc, f.ay, zero_mul, sub_zero, f.ax]
  have hk : (f.x - f.y * Y) * K = f.x - f.y * Y := by
    rw [sub_mul, f.xk, mul_assoc, hy.right]
  apply hp.contains hk ha
  refine ⟨f.a * P, ?_⟩
  rw [add_mul, mul_assoc] at hz
  have he : f.b * P = -(Y * (f.a * P)) := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, hz])
  rw [add_mul, mul_assoc, mul_assoc, he, mul_neg] at ht
  rw [sub_mul, mul_assoc, sub_eq_add_neg, ht]

theorem orthogonal (hf : f.Normalized) (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hp : IsPoint d K P) (hq : IsPair Q (f.x * X + f.y) (Y * f.a + f.b))
    (hl : (f.x * f.a + f.y * f.b) * P = P) (hr : P * (f.x * f.a + f.y * f.b) = P)
    (hpq : P * Q = 0) (hqp : Q * P = 0) :
    IsPair P (f.x - f.y * Y) (f.a - X * f.b) := by
  have he : (Y * f.a + f.b) * P = 0 := by rw [← hq.row, mul_assoc, hqp, mul_zero]
  have hk : P * (f.x * X + f.y) = 0 := by rw [← hq.column, ← mul_assoc, hpq, zero_mul]
  refine ⟨f.kernel hy hp hl he, ?_⟩
  apply op_injective
  exact (f.dual hf).kernel hx.opposite hp.opposite (congrArg op hr) (congrArg op hk)

theorem negative (hf : f.Normalized)
    (hp : IsPoint d K P) (hq : IsPair Q (f.x + f.y) (f.a + f.b))
    (hl : (f.x * f.a + f.y * f.b) * P = P) (hr : P * (f.x * f.a + f.y * f.b) = P)
    (hpq : P * Q = 0) (hqp : Q * P = 0) : IsPair P (f.x - f.y) (f.a - f.b) := by
  have h := f.orthogonal hf f.unit f.unit hp (Q := Q)
    (by rw [f.xk, hf.ka]; exact hq) hl hr hpq hqp
  rwa [f.yk, hf.kb] at h

theorem positive (hf : f.Normalized)
    (hp : IsPoint d K P) (hq : IsPair Q (f.x - f.y) (f.a - f.b))
    (hl : (f.x * f.a + f.y * f.b) * P = P) (hr : P * (f.x * f.a + f.y * f.b) = P)
    (hpq : P * Q = 0) (hqp : Q * P = 0) : IsPair P (f.x + f.y) (f.a + f.b) := by
  have hm : IsCoordinate K (-K) := ⟨by rw [mul_neg, f.kk], by rw [neg_mul, f.kk]⟩
  have he : IsPair Q (f.x * -K + f.y) (-K * f.a + f.b) := by
    rw [mul_neg, neg_mul, f.xk, hf.ka, show -f.x + f.y = -(f.x - f.y) by abel,
      show -f.a + f.b = -(f.a - f.b) by abel]
    constructor
    · rw [mul_neg, hq.column]
    · rw [neg_mul, hq.row]
  have h := f.orthogonal hf hm hm hp he hl hr hpq hqp
  rwa [mul_neg, neg_mul, f.yk, hf.kb, sub_neg_eq_add, sub_neg_eq_add] at h

end B0189.Incidence.Axes
