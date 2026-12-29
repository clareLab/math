module

public import B0189.Incidence.Complement
public import B0189.Incidence.TetrahedronRank

@[expose] public section

namespace B0189.Incidence

open MulOpposite

variable {R : Type} [Ring R] {d : IdempotentDimension R}
  {K P Z X : R}

theorem support_column (hk : K * K = K) (hp : IsCoordinate K P) (hi : P * P = P)
    (hz : IsPoint d K Z) (w e a p : R)
    (haw : a * w = K) (hae : a * e = 0) (hpw : p * w = 0) (hpe : p * e = K)
    (ha : K * a = a) (hq : K * p = p) (hkw : w * K = w)
    (hf : Z = w * (a * Z) + e * (p * Z))
    (ht : (P * a + (K - P) * p) * Z = 0)
    (hx : X * Z = 0) (he : X * e = 0) : X * w = X * w * P := by
  let v := a * Z
  let u := p * Z
  have hv : K * v = v := by unfold v; rw [← mul_assoc, ha]
  have hu : K * u = u := by unfold u; rw [← mul_assoc, hq]
  have hs : P * v + (K - P) * u = 0 := by
    rwa [add_mul, mul_assoc, mul_assoc] at ht
  have h1 : P * v = 0 := by
    have h := congrArg (P * ·) hs
    rwa [mul_add, ← mul_assoc, hi, ← mul_assoc P (K - P), mul_sub, hp.right,
      hi, sub_self, zero_mul, add_zero, mul_zero] at h
  rw [h1, zero_add] at hs
  have h2 : P * u = u := by rwa [sub_mul, hu, sub_eq_zero, eq_comm] at hs
  let W := w * (K - P) + e * P
  have hW : W * K = W := by
    unfold W
    rw [add_mul, mul_assoc, mul_assoc e, sub_mul, hk, hp.right]
  have hw : (a + p) * W = K := by
    unfold W
    rw [mul_add, ← mul_assoc, ← mul_assoc, add_mul a p w, add_mul a p e, haw, hpw, hae, hpe,
      add_zero, zero_add, mul_sub, hk, hp.left, sub_add_cancel]
  have hb : W * (v + u) = Z := by
    unfold W
    rw [add_mul, mul_assoc, mul_assoc e, mul_add (K - P), mul_add P, hs, h1,
      h2, add_zero, zero_add, sub_mul, hv, h1, sub_zero]
    exact hf.symm
  have hc := hz.contains hW hw ⟨_, hb⟩
  have hn : X * W = 0 := by rw [← hc, ← mul_assoc, hx, zero_mul]
  rw [show W = w * (K - P) + e * P from rfl, mul_add, ← mul_assoc X e, he, zero_mul,
    add_zero, ← mul_assoc, mul_sub, sub_eq_zero] at hn
  rwa [mul_assoc, hkw] at hn

theorem support_row (hk : K * K = K) (hp : IsCoordinate K P) (hi : P * P = P)
    (hz : IsPoint d K Z) (r p b e : R)
    (hrb : r * b = K) (hpb : p * b = 0) (hre : r * e = 0) (hpe : p * e = K)
    (hb : b * K = b) (he : e * K = e) (hkr : K * r = r)
    (hf : Z = Z * b * r + Z * e * p)
    (ht : Z * (b * P + e * (K - P)) = 0)
    (hx : Z * X = 0) (hq : p * X = 0) : r * X = P * (r * X) := by
  apply op_injective
  exact support_column (congrArg op hk) hp.opposite (congrArg op hi) hz.opposite
    (op r) (op p) (op b) (op e) (congrArg op hrb) (congrArg op hpb)
    (congrArg op hre) (congrArg op hpe) (congrArg op hb) (congrArg op he) (congrArg op hkr)
    (congrArg op hf) (congrArg op ht) (congrArg op hx) (congrArg op hq)

end B0189.Incidence

end
