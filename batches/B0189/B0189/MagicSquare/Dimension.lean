module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0189

structure IdempotentDimension (R : Type) [Ring R] where
  dim : R → ℝ
  faithful : ∀ {P}, P * P = P → dim P = 0 → P = 0
  add : ∀ {P Q}, P * P = P → Q * Q = Q → P * Q = 0 → Q * P = 0 →
    dim (P + Q) = dim P + dim Q
  cyclic : ∀ {X Y}, X * Y * X = X → dim (X * Y) = dim (Y * X)

namespace IdempotentDimension

variable {R : Type} [Ring R] (d : IdempotentDimension R)

theorem zero : d.dim 0 = 0 := by
  have h := d.add (P := 0) (Q := 0) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
  simpa only [zero_add, left_eq_add] using h

theorem eq_of_mul {P Q : R} (hp : P * P = P) (hq : Q * Q = Q)
    (hpq : P * Q = P) (hqp : Q * P = P) (hd : d.dim P = d.dim Q) : P = Q := by
  have hh : (Q - P) * (Q - P) = Q - P := by
    rw [sub_mul, mul_sub, mul_sub, hq, hpq, hqp, hp, sub_self, sub_zero]
  have ha := d.add hp hh (by rw [mul_sub, hpq, hp, sub_self])
    (by rw [sub_mul, hqp, hp, sub_self])
  rw [add_comm P, sub_add_cancel, hd] at ha
  exact (sub_eq_zero.mp (d.faithful hh (left_eq_add.mp ha))).symm

theorem eq_one {P : R} (hp : P * P = P) (hd : d.dim P = d.dim 1) : P = 1 :=
  d.eq_of_mul hp (one_mul _) (mul_one _) (one_mul _) hd

theorem dim_eq_of_factorization {P X Y : R} (hp : P * P = P)
    (h : X * Y = P) (k : Y * X * (Y * X) = Y * X) : d.dim P = d.dim (Y * X) := by
  have he : P * X * Y = P := by rw [mul_assoc, h, hp]
  have hf : Y * (P * X) = Y * X := by
    rw [← h, ← mul_assoc, ← mul_assoc, mul_assoc (Y * X), k]
  have hg := d.cyclic (X := P * X) (Y := Y) (by rw [he, ← mul_assoc, hp])
  rwa [he, hf] at hg

theorem sum {ι : Type} (s : Finset ι) (P : ι → R)
    (hp : ∀ i, P i * P i = P i) (hz : ∀ i j, i ≠ j → P i * P j = 0) :
    (∑ i ∈ s, P i) * (∑ i ∈ s, P i) = ∑ i ∈ s, P i ∧
      d.dim (∑ i ∈ s, P i) = ∑ i ∈ s, d.dim (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.zero]
  | @insert i s hi ih =>
    have h1 : P i * (∑ j ∈ s, P j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hz i j (fun e => hi (e ▸ hj))
    have h2 : (∑ j ∈ s, P j) * P i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => hz j i (fun e => hi (e ▸ hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, d.add (hp i) ih.1 h1 h2, ih.2]
    simp only [add_mul, mul_add, hp, h1, h2, ih.1, add_zero, zero_add, and_self]

end IdempotentDimension

end B0189
