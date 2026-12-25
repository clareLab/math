module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Finset

namespace Selberg

theorem choose_even_le {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ((2*k).choose (2*j) : ℝ) ≤ (k.choose j : ℝ) * (2*(k:ℝ)-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < k
    · have hrec (n l : ℕ) (hl : l ≤ n) :
          ((n.choose (l+1) : ℕ) : ℝ)*((l:ℝ)+1) =
            (n.choose l : ℝ)*((n:ℝ)-(l:ℝ)) := by
        exact_mod_cast Nat.choose_succ_right_eq n l
      have h1 := hrec (2*k) (2*j) (by omega)
      have h2 := hrec (2*k) (2*j+1) (by omega)
      have h3 := hrec k j hj.le
      push_cast at h1 h2
      have he : ((2*k).choose (2*(j+1)) : ℝ) * (2*(j:ℝ)+1) * ((j:ℝ)+1) =
          ((2*k).choose (2*j) : ℝ) * ((k:ℝ)-(j:ℝ)) * (2*(k:ℝ)-2*(j:ℝ)-1) := by
        rw [show 2*(j+1) = 2*j+1+1 by omega]
        linear_combination ((2*(j:ℝ)+1)/2) * h2 + ((2*(k:ℝ)-2*(j:ℝ)-1)/2) * h1
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hj)
      have hmul : 0 ≤ ((k:ℝ)-(j:ℝ)) * (2*(k:ℝ)-2*(j:ℝ)-1) := by
        apply mul_nonneg <;> linarith
      have hone : 1 ≤ 2*(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hnonneg : 0 ≤ ((2*k).choose (2*(j+1)) : ℝ) := Nat.cast_nonneg _
      have hstep : ((2*k).choose (2*(j+1)) : ℝ) * ((j:ℝ)+1) ≤
          ((2*k).choose (2*(j+1)) : ℝ) * (2*(j:ℝ)+1) * ((j:ℝ)+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hnonneg
      apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
      calc
        _ ≤ _ := hstep
        _ = ((2*k).choose (2*j) : ℝ) * (((k:ℝ)-(j:ℝ))*(2*(k:ℝ)-2*(j:ℝ)-1)) := by
          rw [he, mul_assoc]
        _ ≤ ((k.choose j : ℝ) * (2*(k:ℝ)-1)^j) *
            (((k:ℝ)-(j:ℝ))*(2*(k:ℝ)-2*(j:ℝ)-1)) :=
          mul_le_mul_of_nonneg_right ih hmul
        _ = ((k.choose (j+1) : ℝ) * ((j:ℝ)+1)) *
              ((2*(k:ℝ)-1)^j * (2*(k:ℝ)-2*(j:ℝ)-1)) := by rw [h3]; ring
        _ ≤ ((k.choose (j+1) : ℝ) * ((j:ℝ)+1)) * (2*(k:ℝ)-1)^(j+1) := by
          rw [pow_succ]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          linarith [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*k < 2*(j+1)), Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by
        have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith) _)

theorem two_point_even_moment {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    ((a+b)^(2*k) + (a-b)^(2*k))/2 ≤ (a^2 + (2*(k:ℝ)-1)*b^2)^k := by
  classical
  let F (l : ℕ) : ℝ := b^l * a^(2*k-l) * ((2*k).choose l : ℝ)
  have he : ((a+b)^(2*k)+(a-b)^(2*k))/2 =
      ∑ l ∈ (range (2*k+1)).filter Even, F l := by
    rw [add_comm a b, sub_eq_neg_add, add_pow b a, add_pow (-b) a, ← sum_add_distrib,
      div_eq_mul_inv, sum_mul, sum_filter]
    apply sum_congr rfl
    intro l _
    rcases Nat.even_or_odd l with hl | hl
    · rw [hl.neg_pow, ite_eq_left hl]
      dsimp [F]
      ring
    · rw [hl.neg_pow, ite_eq_right (Nat.not_even_iff_odd.mpr hl)]
      ring
  have hindex : (range (2*k+1)).filter Even = (range (k+1)).image (fun j => 2*j) := by
    ext l
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hl, h⟩
      obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp h
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, even_iff_two_dvd.mpr ⟨j,rfl⟩⟩
  rw [he, hindex, sum_image (fun i _ j _ hij => by omega), add_comm (a^2),
    add_pow ((2*(k:ℝ)-1)*b^2) (a^2)]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hsub : 2*k-2*j = 2*(k-j) := by omega
  simp only [F, hsub, pow_mul, mul_pow]
  have hf := mul_le_mul_of_nonneg_left (choose_even_le hk j)
    (mul_nonneg (pow_nonneg (sq_nonneg b) j) (pow_nonneg (sq_nonneg a) (k-j)))
  exact hf.trans_eq (by ring)

end Selberg
