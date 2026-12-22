module

public import B0007.Statements.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0007
open Statements Finset

def layerSum (k d : ℕ) := ∑ r ∈ range d, ∑ j ∈ range (r + 1), Nat.choose k j

theorem layerSum_eq (k d : ℕ) : layerSum k d = certificateBound k d := by
  induction d with
  | zero => simp [layerSum, certificateBound]
  | succ d ih =>
    have step : ∀ j ∈ range d, (d + 1 - j) * k.choose j = (d - j) * k.choose j + k.choose j := by
      intro j hj
      rw [Nat.sub_add_comm (mem_range.mp hj).le, Nat.succ_mul]
    unfold layerSum certificateBound at *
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

end B0007
