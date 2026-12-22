module

public import B0018.ResidueClasses
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {f : LatticeMap} {d e W H X Y : ℕ}

theorem divisibleCount_mono (wx : W ≤ X) (hy : H ≤ Y) :
    divisibleCount f d e W H ≤ divisibleCount f d e X Y :=
  card_le_card (filter_subset_filter _ (product_subset_product
    (range_mono wx) (range_mono hy)))

theorem discrepancy (hf : ResidueInjective f) (pd : 0 < d) (pe : 0 < e) (W H : ℕ) :
    |(divisibleCount f d e W H : ℚ) - (W:ℚ)*H / ((d:ℚ)*e)| ≤ (W:ℚ)+H+(d:ℚ)*e := by
  let m := d*e
  let x := W/m
  let y := H/m
  let N := divisibleCount f d e W H
  have pos : 0 < m := Nat.mul_pos pd pe
  have floor (n) : n/m*m ≤ n := by rw [mul_comm]; exact Nat.mul_div_le ..
  have ceil (n) : n ≤ (n/m+1)*m := by
    have := Nat.mod_lt n pos
    have := Nat.mod_add_div n m
    rw [add_mul, one_mul, mul_comm (n/m)]
    omega
  have low : x*y*m ≤ N := by
    rw [← divisibleCount_mul_eq hf pd pe]
    exact divisibleCount_mono (floor W) (floor H)
  have high : N ≤ (x+1)*(y+1)*m := by
    rw [← divisibleCount_mul_eq hf pd pe]
    exact divisibleCount_mono (ceil W) (ceil H)
  have left : W*H ≤ N*m + (W+H+m)*m := by
    calc
      _ ≤ ((x+1)*m)*((y+1)*m) := Nat.mul_le_mul (ceil W) (ceil H)
      _ = x*y*m*m + (x*m+y*m+m)*m := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right m low)
        (Nat.mul_le_mul_right m (Nat.add_le_add_right (Nat.add_le_add (floor W) (floor H)) m))
  have right : N*m ≤ W*H + (W+H+m)*m := by
    calc
      _ ≤ (x+1)*(y+1)*m*m := Nat.mul_le_mul_right m high
      _ = (x*m)*(y*m) + (x*m+y*m+m)*m := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul (floor W) (floor H))
        (Nat.mul_le_mul_right m (Nat.add_le_add_right (Nat.add_le_add (floor W) (floor H)) m))
  have q : (0:ℚ) < m := by exact_mod_cast pos
  have l : (W:ℚ)*H ≤ N*(m:ℚ) + ((W:ℚ)+H+m)*m := by exact_mod_cast left
  have r : (N:ℚ)*m ≤ (W:ℚ)*H + ((W:ℚ)+H+m)*m := by exact_mod_cast right
  rw [← Nat.cast_mul (α := ℚ) d e, abs_le]
  change -((W:ℚ)+H+m) ≤ N - (W:ℚ)*H/m ∧ (N:ℚ) - (W:ℚ)*H/m ≤ (W:ℚ)+H+m
  constructor
  · rw [le_sub_comm, div_le_iff₀ q]
    linarith
  · rw [sub_le_comm, le_div_iff₀ q]; linarith

end B0018
