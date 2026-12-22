module

public import B0035.Window
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def qs (n L : ℕ) (Q : Matrix (ZMod n) (ZMod n) ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun i u => if |arc n i u| ≤ L then Q i u else 0

def ql (n L : ℕ) (Q : Matrix (ZMod n) (ZMod n) ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun i u => if |arc n i u| ≤ L then 0 else Q i u

def wl (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ := ∑ i, ∑ u, ql n L Q i u

def phiS (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (y : ℤ) : ℝ :=
  ∑ j, ∑ v, qs n L Q j v * cr n y j v

def phiL (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (y : ℤ) : ℝ :=
  ∑ j, ∑ v, ql n L Q j v * cr n y j v

def sigL (n a L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ j, ∑ v, ql n L Q j v * ((min |arc n j v| a : ℤ) : ℝ)

def shortCost (n a L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ u, ∑ j, ∑ v, qs n L Q i u * qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|

def bandRowAt (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (c : ℤ) : ℝ :=
  ∑ i, ∑ u, qs n L Q i u * |phiS n L Q (c - i.val - 1) + arc n i u - 1|

def bandRow (n a L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  bandRowAt n L Q 0 + bandRowAt n L Q a

def er (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (c : ℤ) (i u : ZMod n) : ℝ :=
  ∑ j, ∑ v, ql n L Q j v * (ncnt n (c - i.val - 1) (hd n j v) (hd n j v + (arc n i u - 1)) : ℝ)

end

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

omit [NeZero n] in
theorem qs_add_ql (i u : ZMod n) : qs n L Q i u + ql n L Q i u = Q i u := by
  unfold qs ql; split_ifs <;> simp

theorem qs_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i u : ZMod n) : 0 ≤ qs n L Q i u := by
  unfold qs; split_ifs
  · exact nonneg_of_mem_doublyStochastic hQ
  · exact le_rfl

theorem ql_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i u : ZMod n) : 0 ≤ ql n L Q i u := by
  unfold ql; split_ifs
  · exact le_rfl
  · exact nonneg_of_mem_doublyStochastic hQ

theorem qs_le (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i u : ZMod n) : qs n L Q i u ≤ Q i u := by
  have := ql_nonneg (L := L) hQ i u
  linarith [qs_add_ql (L := L) (Q := Q) i u]

omit [NeZero n] in
theorem qs_of_long {i u : ZMod n} (h : ¬ |arc n i u| ≤ L) : qs n L Q i u = 0 := by
  unfold qs; rw [ite_eq_right h]

omit [NeZero n] in
theorem ql_of_short {i u : ZMod n} (h : |arc n i u| ≤ L) : ql n L Q i u = 0 := by
  unfold ql; rw [ite_eq_left h]

theorem wl_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) : 0 ≤ wl n L Q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun u _ => ql_nonneg hQ i u

theorem phiS_add_phiL (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (y : ℤ) :
    phiS n L Q y + phiL n L Q y = windingSum n Q := by
  rw [← sum_mul_cr_eq_windingSum hQ y]
  unfold phiS phiL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← add_mul, qs_add_ql]

theorem sum_rows_mul (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (F : ZMod n → ZMod n → ℝ)
    (g : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ i, ∑ u, Q i u * ∑ j, ∑ v, F j v * g j v i = ∑ j, ∑ v, F j v * ∑ i, g j v i := by
  calc ∑ i, ∑ u, Q i u * ∑ j, ∑ v, F j v * g j v i
      = ∑ i, ∑ j, ∑ v, F j v * g j v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hQ, one_mul]
    _ = ∑ j, ∑ i, ∑ v, F j v * g j v i := Finset.sum_comm
    _ = ∑ j, ∑ v, ∑ i, F j v * g j v i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ v, F j v * ∑ i, g j v i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]

theorem short_pair_cost (P : Params n a) (hL : 2 * L + 1 ≤ a) {i u j v : ZMod n}
    (hiu : |arc n i u| ≤ L) (hjv : |arc n j v| ≤ L) :
    |(abar n a i j : ℝ) - bbar n a u v|
      = |(npair n 0 i u j v : ℝ)| + |(npair n a i u j v : ℝ)| := by
  have key := ncnt_mul_eq_zero P ((i.val : ℤ) + j.val + 1) (hd n i u + hd n j v) (by
    unfold hd
    rw [abs_le] at hiu hjv ⊢
    constructor <;> omega)
  have hc : |(abar n a i j : ℝ) - bbar n a u v|
      = ((|npair n 0 i u j v - npair n a i u j v| : ℤ) : ℝ) := by
    exact_mod_cast abs_abar_sub_bbar_eq_npair a i u j v
  rw [hc]
  rcases mul_eq_zero.1 key with h | h
  · rw [show npair n 0 i u j v = 0 from h]; simp
  · rw [show npair n a i u j v = 0 from h]; simp

theorem short_pair_cost' (P : Params n a) (hL : 2 * L + 1 ≤ a) (i u j v : ZMod n) :
    qs n L Q i u * qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|
      = qs n L Q i u * (qs n L Q j v
          * (|(npair n 0 i u j v : ℝ)| + |(npair n a i u j v : ℝ)|)) := by
  by_cases hiu : |arc n i u| ≤ L
  · by_cases hjv : |arc n j v| ≤ L
    · rw [short_pair_cost P hL hiu hjv]; ring
    · rw [qs_of_long hjv]; ring
  · rw [qs_of_long hiu]; ring

theorem short_band_decomp (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (c : ℤ) (i u : ZMod n) :
    ∑ j, ∑ v, qs n L Q j v * (npair n c i u j v : ℝ)
      = phiS n L Q (c - i.val - 1) + arc n i u - 1 - er n L Q c i u := by
  have hall := row_identity hQ c i u
  have hlong : ∑ j, ∑ v, ql n L Q j v * (npair n c i u j v : ℝ)
      = phiL n L Q (c - i.val - 1) + er n L Q c i u := by
    unfold phiL er
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [npair_split_row]
    push_cast
    ring
  have hsplit : ∑ j, ∑ v, Q j v * (npair n c i u j v : ℝ)
      = ∑ j, ∑ v, qs n L Q j v * (npair n c i u j v : ℝ)
        + ∑ j, ∑ v, ql n L Q j v * (npair n c i u j v : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← add_mul, qs_add_ql]
  have hJ := phiS_add_phiL (L := L) hQ (c - i.val - 1)
  linarith

theorem window_row (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L) (hLn : 2 * L ≤ n)
    (c : ℤ) : ∑ i, ∑ u, qs n L Q i u * |er n L Q c i u| ≤ 2 * L * wl n L Q := by
  have hpt : ∀ i u : ZMod n, qs n L Q i u * |er n L Q c i u|
      ≤ Q i u * ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) := by
    intro i u
    by_cases hiu : |arc n i u| ≤ L
    · have hle : |er n L Q c i u| ≤ ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) := by
        unfold er
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (ql_nonneg hQ j v)]
        refine mul_le_mul_of_nonneg_left ?_ (ql_nonneg hQ j v)
        have hw := abs_ncnt_le_window (n := n) (c - i.val - 1) (hd n j v) (arc n i u - 1)
          (-(L : ℤ) - 1) (2 * L) hLn (by rw [abs_le] at hiu; omega) (by omega)
          (by rw [abs_le] at hiu; push_cast; omega) (by push_cast; omega)
        convert hw using 3
        ring_nf
      have hs := qs_nonneg (L := L) hQ i u
      calc qs n L Q i u * |er n L Q c i u|
          ≤ qs n L Q i u * ∑ j, ∑ v, ql n L Q j v
              * (if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hle hs
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (qs_le hQ i u) ?_
            exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun v _ =>
              mul_nonneg (ql_nonneg hQ j v) (by split_ifs <;> norm_num)
    · rw [qs_of_long hiu, zero_mul]
      exact mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun v _ => mul_nonneg (ql_nonneg hQ j v) (by split_ifs <;> norm_num))
  calc ∑ i, ∑ u, qs n L Q i u * |er n L Q c i u|
      ≤ ∑ i, ∑ u, Q i u * ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => hpt i u
    _ = ∑ j, ∑ v, ql n L Q j v * ∑ i : ZMod n,
          (if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
        sum_rows_mul hQ (ql n L Q) fun j v i =>
          if (c - 1 + L - hd n j v - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0
    _ = ∑ j, ∑ v, ql n L Q j v * (2 * L : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
        rw [count_sub_int _ _ hLn]
    _ = 2 * L * wl n L Q := by
        unfold wl
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast
        ring

theorem shortCost_ge_bandRow (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) : bandRow n a L Q - 4 * L * wl n L Q ≤ shortCost n a L Q := by
  have hLn : 2 * L ≤ n := by have := P.two_a; omega
  have hpt : ∀ i u : ZMod n,
      qs n L Q i u * |phiS n L Q (0 - i.val - 1) + arc n i u - 1|
        + qs n L Q i u * |phiS n L Q ((a : ℤ) - i.val - 1) + arc n i u - 1|
        - qs n L Q i u * |er n L Q 0 i u| - qs n L Q i u * |er n L Q a i u|
      ≤ ∑ j, ∑ v, qs n L Q i u * qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
    intro i u
    have hs := qs_nonneg (L := L) hQ i u
    have hc : ∀ c : ℤ, |phiS n L Q (c - i.val - 1) + arc n i u - 1| - |er n L Q c i u|
        ≤ ∑ j, ∑ v, qs n L Q j v * |(npair n c i u j v : ℝ)| := by
      intro c
      have h1 : |∑ j, ∑ v, qs n L Q j v * (npair n c i u j v : ℝ)|
          ≤ ∑ j, ∑ v, qs n L Q j v * |(npair n c i u j v : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (qs_nonneg hQ j v)]
      rw [short_band_decomp hQ c i u] at h1
      have h2 := abs_sub_abs_le_abs_sub (phiS n L Q (c - i.val - 1) + arc n i u - 1)
        (er n L Q c i u)
      linarith
    have e : ∑ j, ∑ v, qs n L Q i u * qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v|
        = qs n L Q i u * (∑ j, ∑ v, qs n L Q j v * |(npair n 0 i u j v : ℝ)|
          + ∑ j, ∑ v, qs n L Q j v * |(npair n a i u j v : ℝ)|) := by
      simp only [short_pair_cost' P hL, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [e]
    have h0 := hc 0
    have ha := hc a
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) =>
    Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (ZMod n))) => hpt i u
  have w0 := window_row (L := L) hQ hL1 hLn 0
  have wa := window_row (L := L) hQ hL1 hLn a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  unfold bandRow bandRowAt shortCost
  simp only [zero_sub] at hsum ⊢
  linarith

end B0035
