module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0173

open Finset

theorem le_card_filter_pos_of_two_value_bounds {ι : Type*} (S : Finset ι) {α β ε : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (z : ι → ℝ) (hz : ∀ j ∈ S, 0 ≤ z j)
    (hlow : ∀ b : ι → ℝ, (∀ j, b j = α ∨ b j = β) →
      (1 - ε) * ∑ j ∈ S, b j ≤ ∑ j ∈ S, z j * b j)
    (hup : ∀ b : ι → ℝ, (∀ j, b j = α ∨ b j = β) →
      ∑ j ∈ S, z j * b j ≤ (1 + ε) * ∑ j ∈ S, b j) :
    ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2) * S.card ≤
      ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 + 2 * ε * α * β) *
        (S.filter fun j => 0 < z j).card := by
  have hkk : ((S.filter fun j => 0 < z j).card : ℝ) +
      ((S.filter fun j => ¬ 0 < z j).card : ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (p := fun j => 0 < z j)
  have hzero : ∀ j ∈ S, ¬ 0 < z j → z j = 0 := fun j hj h => le_antisymm (not_lt.1 h) (hz j hj)
  have h1 : ∑ j ∈ S, z j * (if 0 < z j then α else β) = α * ∑ j ∈ S, z j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h
    · ring
    · rw [hzero j hj h]
      ring
  have h2 : ∑ j ∈ S, z j * (if 0 < z j then β else α) = β * ∑ j ∈ S, z j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h
    · ring
    · rw [hzero j hj h]
      ring
  have h3 : ∑ j ∈ S, (if 0 < z j then α else β) =
      ((S.filter fun j => 0 < z j).card : ℝ) * α +
        ((S.filter fun j => ¬ 0 < z j).card : ℝ) * β := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h4 : ∑ j ∈ S, (if 0 < z j then β else α) =
      ((S.filter fun j => 0 < z j).card : ℝ) * β +
        ((S.filter fun j => ¬ 0 < z j).card : ℝ) * α := by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hA : (1 - ε) * ∑ j ∈ S, (if 0 < z j then α else β) ≤
      ∑ j ∈ S, z j * (if 0 < z j then α else β) := hlow _ fun j => by
    by_cases h : 0 < z j
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have hB : ∑ j ∈ S, z j * (if 0 < z j then β else α) ≤
      (1 + ε) * ∑ j ∈ S, (if 0 < z j then β else α) := hup _ fun j => by
    by_cases h : 0 < z j
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  rw [h1, h3] at hA
  rw [h2, h4] at hB
  rw [← hkk]
  nlinarith [mul_le_mul_of_nonneg_left hA hβ.le, mul_le_mul_of_nonneg_left hB hα]

end B0173
