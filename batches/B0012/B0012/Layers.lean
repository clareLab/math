module

public import B0012.Statements.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0012
open Statements Finset

def layers (k d : ℕ) := ∑ r ∈ range d, ∑ j ∈ range (r + 1), Nat.choose k j

theorem layers_eq (k d : ℕ) : layers k d = radius k d := by
  induction d with
  | zero => simp [layers, radius]
  | succ d ih =>
    have step : ∀ j ∈ range d, (d + 1 - j) * k.choose j = (d - j) * k.choose j + k.choose j := by
      intro j hj
      rw [Nat.sub_add_comm (mem_range.mp hj).le, Nat.succ_mul]
    unfold layers radius at *
    rw [sum_range_succ, ih, sum_range_succ (fun j => (d + 1 - j) * k.choose j),
      sum_congr rfl step, sum_add_distrib, sum_range_succ (fun j => k.choose j),
      Nat.add_sub_cancel_left, Nat.one_mul]
    omega

theorem layer_count {α : Type} (S : Finset α) (len : α → ℕ) (d : ℕ) :
    (∑ c ∈ S, (d - len c)) = ∑ r ∈ range d, (S.filter fun c => len c ≤ r).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step (c : α) : d + 1 - len c = (d - len c) + if len c ≤ d then 1 else 0 := by
      split <;> omega
    rw [sum_range_succ, ← ih]
    simp_rw [step]
    rw [sum_add_distrib, ← sum_filter]
    simp

theorem layer_bound (k r : ℕ) :
    (∑ j ∈ range (r + 1), Nat.choose k j) ≤ (k + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have extra := Nat.choose_le_pow k (r + 1)
    rw [Nat.pow_succ] at extra
    rw [sum_range_succ, Nat.pow_succ, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (extra.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.le_succ k) r))) ih

theorem count_order (k d : ℕ) : radius k d ≤ d * (k + 1) ^ (d - 1) := by
  have each (r : ℕ) (hr : r ∈ range d) :
      (∑ j ∈ range (r + 1), Nat.choose k j) ≤ (k + 1) ^ (d - 1) := by
    have := mem_range.mp hr
    exact (layer_bound k r).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  rw [← layers_eq, layers]
  simpa only [card_range, nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul _ _ _ each

end B0012
