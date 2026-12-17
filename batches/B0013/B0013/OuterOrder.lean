module

public import B0013.Outer
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0013
open Statements Finset

variable {X : Finset ℕ} {q : Block} {a : Assignment} {d k : ℕ}

theorem outer_order {k b d : ℕ} (width : 2 ≤ d) (cap : b ≤ k) :
    outerRadius k b d ≤
      (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) := by
  let L := (k+1)^(d-1)
  have grow : k+1 ≤ L := Nat.le_self_pow (by omega : d-1 ≠ 0) _
  have estimate : radius b d ≤ d * L :=
    (count_order b d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have base : (k + radius b d)*2 + 1 ≤ (2*d+3)*L := by
    rw [add_mul (2*d), mul_assoc 2 d]
    omega
  have pow := Nat.pow_le_pow_left base (d-2)
  have pos : 1 ≤ L^(d-2)*(k+1) := by
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < L)) (Nat.succ_pos _)
  have step : k*2 * ((k + radius b d)*2 + 1)^(d-2) ≤
      ((k+1)*2) * (((2*d+3)*L)^(d-2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ k)) pow
  apply (Nat.mul_le_mul_right d (Nat.add_le_add pos step)).trans_eq
  rw [Nat.add_comm 1 ((d-1)*(d-2)), pow_succ, pow_mul, mul_pow]
  unfold L
  ring

end B0013
