module

public import B0099.Jordan.Basic

@[expose] public section

namespace B0164

open B0099

variable {r q : ℕ}

def refinedWeight (x : JordanBasis r q) : ℤ :=
  2 * (q : ℤ) * weight x + if weight x < 0 then (x.1.2.1.val : ℤ) else -(x.1.2.1.val : ℤ)

theorem refinedWeight_lt_of_weight_lt {x y : JordanBasis r q} (h : weight y < weight x) :
    refinedWeight y < refinedWeight x := by
  have hx := x.1.2.1.isLt
  have hy := y.1.2.1.isLt
  have key : 0 ≤ 2 * (q : ℤ) * (weight x - weight y - 1) :=
    mul_nonneg (by positivity) (by omega)
  have e : 2 * (q : ℤ) * (weight x - weight y - 1) =
      2 * (q : ℤ) * weight x - 2 * (q : ℤ) * weight y - 2 * (q : ℤ) := by ring
  rw [e] at key
  unfold refinedWeight
  split_ifs <;> omega

theorem refinedWeight_sub_of_weight_eq {x y : JordanBasis r q} (h : weight x = weight y) :
    refinedWeight x - refinedWeight y = if weight x < 0 then
      (x.1.2.1.val : ℤ) - y.1.2.1.val else (y.1.2.1.val : ℤ) - x.1.2.1.val := by
  unfold refinedWeight
  rw [← h]
  split_ifs <;> ring

theorem refinedWeight_eq_of_eq {x y : JordanBasis r q} (h1 : weight x = weight y)
    (h2 : x.1.2.1.val = y.1.2.1.val) : refinedWeight x = refinedWeight y := by
  have := refinedWeight_sub_of_weight_eq h1
  rw [h2] at this
  split_ifs at this <;> omega

theorem weight_eq_of_refinedWeight_eq {x y : JordanBasis r q}
    (h : refinedWeight x = refinedWeight y) :
    weight x = weight y ∧ x.1.2.1.val = y.1.2.1.val ∧ x.1.2.2.val = y.1.2.2.val := by
  have h1 : weight x = weight y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have := refinedWeight_lt_of_weight_lt h3
      omega
    · have := refinedWeight_lt_of_weight_lt h3
      omega
  have h2 := refinedWeight_sub_of_weight_eq h1
  have h3 : x.1.2.1.val = y.1.2.1.val := by
    rw [h] at h2
    split_ifs at h2 <;> omega
  have e1 := weight_eq x
  have e2 := weight_eq y
  exact ⟨h1, h3, by omega⟩

theorem refinedWeight_eq_of_reflection {x y : JordanBasis r q}
    (h : refinedWeight (reflection x) = refinedWeight (reflection y)) :
    refinedWeight x = refinedWeight y := by
  obtain ⟨h1, h2, -⟩ := weight_eq_of_refinedWeight_eq h
  rw [weight_reflection, weight_reflection] at h1
  exact refinedWeight_eq_of_eq (by omega) h2

end B0164
