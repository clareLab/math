module

public import B0035.Long
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem fV_two_mul_eq (a : ℕ) (i u : ZMod n) :
    fV n a (2 * u) = fZ n a (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) := by
  rw [← fZ_cast, show 2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1) = 2 * hd n i u by
    unfold hd; ring]
  push_cast
  rw [hd_cast]

theorem diag_le (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) :
    ∑ i, ∑ u, Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)| ≤ 8 * L + wl n L Q := by
  obtain ⟨m, hm⟩ := P.even
  have hn2 : n = 2 * m := by omega
  have hk : 2 * L ≤ m := by have := P.two_a; omega
  have hℓ : 2 * (2 * L) ≤ n := by omega
  have hL1' : (1 : ℤ) ≤ L := by exact_mod_cast hL1
  have hpt : ∀ i u : ZMod n, Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|
      ≤ Q i u * ((if ((0 : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0)
          + (if ((a : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0))
        + ql n L Q i u := by
    intro i u
    have hq : 0 ≤ Q i u := nonneg_of_mem_doublyStochastic hQ
    rw [fV_two_mul_add_one, fV_two_mul_eq a i u]
    by_cases hs : |arc n i u| ≤ L
    · rw [ql_of_short hs, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ hq
      obtain ⟨hρ1, hρ2⟩ := abs_le.mp hs
      have e : (fZ n a (2 * (i.val : ℤ) + 1) : ℝ)
            - fZ n a (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1))
          = (ncnt n a (2 * (i.val : ℤ) + 1) (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) : ℝ)
            - ncnt n 0 (2 * (i.val : ℤ) + 1) (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) := by
        have h0 := fZ_sub (n := n) a (2 * (i.val : ℤ) + 1)
          (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1))
        have h1 : (fZ n a (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) : ℝ)
              - fZ n a (2 * (i.val : ℤ) + 1)
            = (ncnt n 0 (2 * (i.val : ℤ) + 1) (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) : ℝ)
              - ncnt n a (2 * (i.val : ℤ) + 1)
                (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1)) := by
          exact_mod_cast h0
        linarith
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [add_comm]
      refine add_le_add ?_ ?_
      · have hw := abs_ncnt_le_window (n := n) 0 (2 * (i.val : ℤ) + 1) (2 * arc n i u - 1)
          (-(2 * (L : ℤ)) - 1) (2 * (2 * L)) hℓ (by linarith) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith)
        rwa [show (0 : ℤ) - (2 * (i.val : ℤ) + 1) - 1 - (-(2 * (L : ℤ)) - 1)
          = (0 : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ) by ring] at hw
      · have hw := abs_ncnt_le_window (n := n) a (2 * (i.val : ℤ) + 1) (2 * arc n i u - 1)
          (-(2 * (L : ℤ)) - 1) (2 * (2 * L)) hℓ (by linarith) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith)
        rwa [show (a : ℤ) - (2 * (i.val : ℤ) + 1) - 1 - (-(2 * (L : ℤ)) - 1)
          = (a : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ) by ring] at hw
    · have hl : ql n L Q i u = Q i u := by unfold ql; rw [ite_eq_right hs]
      rw [hl]
      have h1 := abs_fZ_sub_le_one P (2 * (i.val : ℤ) + 1)
        (2 * (i.val : ℤ) + 1 + (2 * arc n i u - 1))
      have h2 : (0 : ℝ) ≤ (if ((0 : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0)
          + (if ((a : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0) := by
        apply add_nonneg <;> split_ifs <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_nonneg hq h2]
  have hcnt : ∀ c : ℤ, ∑ i : ZMod n,
      (if (c + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ) then (1 : ℝ) else 0)
        = 2 * (2 * L : ℕ) := fun c => count_sub_two_mul hn2 _ _ hk
  calc ∑ i, ∑ u, Q i u * |(fV n a (2 * i + 1) : ℝ) - fV n a (2 * u)|
      ≤ ∑ i, ∑ u, (Q i u * ((if ((0 : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0)
          + (if ((a : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0))
        + ql n L Q i u) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => hpt i u
    _ = 8 * L + wl n L Q := by
        simp only [Finset.sum_add_distrib]
        rw [sum_mul_row hQ (fun i => (if ((0 : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n
              < (2 * (2 * L) : ℕ) then (1 : ℝ) else 0)
          + (if ((a : ℤ) + 2 * L - 1 - 2 * (i.val : ℤ)) % n < (2 * (2 * L) : ℕ)
              then (1 : ℝ) else 0)), Finset.sum_add_distrib, hcnt, hcnt]
        unfold wl
        push_cast
        ring

end B0035
