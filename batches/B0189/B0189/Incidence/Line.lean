module

public import B0189.MagicSquare.Dimension
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0189.IdempotentDimension

variable {R : Type} [Ring R] (d : IdempotentDimension R)

open MulOpposite

def opposite : IdempotentDimension Rᵐᵒᵖ where
  dim x := d.dim (unop x)
  faithful := by
    intro P h e
    apply unop_injective
    exact d.faithful (congrArg unop h) e
  add := by
    intro P Q h k a b
    exact d.add (congrArg unop h) (congrArg unop k) (congrArg unop b) (congrArg unop a)
  cyclic := by
    intro X Y h
    apply Eq.symm
    apply d.cyclic
    rw [mul_assoc]
    exact congrArg unop h

theorem eq_image {P Q : R} (hp : P * P = P) (hq : Q * Q = Q)
    (h : Q * P = P) (he : d.dim P = d.dim Q) : P * Q = Q := by
  have hh : P * Q * P = P := by rw [mul_assoc, h, hp]
  exact d.eq_of_mul (by rw [← mul_assoc, hh]) hq (by rw [mul_assoc, hq])
    (by rw [← mul_assoc, h]) (by rw [d.cyclic hh, h, he])

theorem image_of_factorization {P A U K : R} (hp : P * P = P)
    (ha : A * K = A) (hu : U * A = K) (he : d.dim P = d.dim K)
    (h : A * U * P = P) : P * A = A := by
  have hh : A * U * A = A := by rw [mul_assoc, hu, ha]
  have hk : A * U * (A * U) = A * U := by rw [← mul_assoc, hh]
  have hf := d.eq_image hp hk h (by rw [d.cyclic hh, hu, he])
  calc
    P * A = P * (A * U * A) := by rw [hh]
    _ = A := by rw [← mul_assoc, hf, hh]

theorem dim_sub {T N : R} (ht : T * T = T) (hn : N * N = N)
    (hl : T * N = N) (hr : N * T = N) : d.dim (T - N) = d.dim T - d.dim N := by
  have hs : (T - N) * (T - N) = T - N := by
    rw [sub_mul, mul_sub, mul_sub, ht, hl, hr, hn, sub_self, sub_zero]
  have hd := d.add hs hn (by rw [sub_mul, hl, hn, sub_self])
    (by rw [mul_sub, hr, hn, sub_self])
  rw [sub_add_cancel] at hd
  exact eq_sub_iff_add_eq.mpr hd.symm

theorem sum_image {A B U V K L : R} (ha : A * K = A) (hb : B * K = B)
    (hu : U * A = K) (hv : V * B = K) (hu' : U * B = 0) (hv' : V * A = 0)
    (hl : L * L = L) (hla : L * A = A) (hlb : L * B = B)
    (hd : d.dim L = d.dim K + d.dim K) : (A * U + B * V) * L = L := by
  have he : A * U * A = A := by rw [mul_assoc, hu, ha]
  have hf : B * V * B = B := by rw [mul_assoc, hv, hb]
  have hp : A * U * (A * U) = A * U := by rw [← mul_assoc, he]
  have hq : B * V * (B * V) = B * V := by rw [← mul_assoc, hf]
  have hx : A * U * (B * V) = 0 := by rw [← mul_assoc, mul_assoc A, hu', mul_zero, zero_mul]
  have hy : B * V * (A * U) = 0 := by rw [← mul_assoc, mul_assoc B, hv', mul_zero, zero_mul]
  apply d.eq_image _ hl
  · rw [mul_add, ← mul_assoc, ← mul_assoc, hla, hlb]
  · rw [d.add hp hq hx hy, d.cyclic he, d.cyclic hf, hu, hv, hd]
  · rw [add_mul, mul_add, mul_add, hp, hx, hy, hq, add_zero, zero_add]

theorem collinear {A B U V K T N Z : R} (ha : A * K = A) (hb : B * K = B)
    (hu : U * A = K) (hv : V * B = K) (hu' : U * B = 0) (hv' : V * A = 0)
    (ht : T * T = T) (hn : N * N = N) (hl : T * N = N) (hr : N * T = N)
    (hta : T * A = A) (htb : T * B = B) (htz : T * Z = Z)
    (hna : N * A = 0) (hnb : N * B = 0) (hnz : N * Z = 0)
    (hd : d.dim T = 3 * d.dim K) (he : d.dim N = d.dim K) :
    A * (U * Z) + B * (V * Z) = Z := by
  have hs : (T - N) * (T - N) = T - N := by
    rw [sub_mul, mul_sub, mul_sub, ht, hl, hr, hn, sub_self, sub_zero]
  have hi := d.sum_image ha hb hu hv hu' hv' hs
    (by rw [sub_mul, hta, hna, sub_zero]) (by rw [sub_mul, htb, hnb, sub_zero])
    (by rw [d.dim_sub ht hn hl hr, hd, he]; linarith)
  have hz : (T - N) * Z = Z := by rw [sub_mul, htz, hnz, sub_zero]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  calc
    _ = (A * U + B * V) * ((T - N) * Z) := by rw [hz]
    _ = Z := by rw [← mul_assoc, hi, hz]

end B0189.IdempotentDimension
