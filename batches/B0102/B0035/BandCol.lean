module

public import B0035.Long
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def bandColAt (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (c : ℤ) : ℝ :=
  ∑ i, ∑ u, qs n L Q i u * |phiS n L Q (c - hd n i u) + arc n i u - 1|

def bandCol (n a L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  bandColAt n L Q 0 + bandColAt n L Q a

def ec (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (c : ℤ) (i u : ZMod n) : ℝ :=
  ∑ j, ∑ v, ql n L Q j v * (ncnt n (c - hd n i u) ((j.val : ℤ) - (arc n i u - 1)) j.val : ℝ)

def pcol (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (u : ZMod n) : ℝ :=
  ∑ i, if 1 ≤ arc n i u then qs n L Q i u else 0

def mcol (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (u : ZMod n) : ℝ :=
  ∑ i, qs n L Q i u

def tcol (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (u : ZMod n) : ℝ :=
  ∑ i, qs n L Q i u * (tau n i u : ℝ)

def colInd (n : ℕ) (u j v : ZMod n) : ℤ := if v = u ∧ 1 ≤ arc n j v then 1 else 0

end

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem short_band_decomp_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (c : ℤ) (i u : ZMod n) :
    ∑ j, ∑ v, qs n L Q j v * (npair n c i u j v : ℝ)
      = phiS n L Q (c - hd n i u) + arc n i u - 1 - ec n L Q c i u := by
  have hall := row_identity hQ c i u
  have hlong : ∑ j, ∑ v, ql n L Q j v * (npair n c i u j v : ℝ)
      = phiL n L Q (c - hd n i u) + ec n L Q c i u := by
    unfold phiL ec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [npair_split_col]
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
  have hJ := phiS_add_phiL (L := L) hQ (c - hd n i u)
  linarith

theorem window_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L) (hLn : 2 * L ≤ n) (c : ℤ) :
    ∑ i, ∑ u, qs n L Q i u * |ec n L Q c i u| ≤ 2 * L * wl n L Q := by
  have hpt : ∀ i u : ZMod n, qs n L Q i u * |ec n L Q c i u|
      ≤ Q i u * ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) := by
    intro i u
    by_cases hiu : |arc n i u| ≤ L
    · have hle : |ec n L Q c i u| ≤ ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) := by
        unfold ec
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (ql_nonneg hQ j v)]
        refine mul_le_mul_of_nonneg_left ?_ (ql_nonneg hQ j v)
        obtain ⟨h1, h2⟩ := abs_le.mp hiu
        have hL1' : (1 : ℤ) ≤ L := by exact_mod_cast hL1
        have hw := abs_ncnt_le_window (n := n) (c - hd n i u) ((j.val : ℤ) - (arc n i u - 1))
          (arc n i u - 1) (-(L : ℤ) - 1) (2 * L) hLn (by linarith) (by linarith)
          (by push_cast; linarith) (by push_cast; linarith)
        rw [sub_add_cancel,
          show c - hd n i u - ((j.val : ℤ) - (arc n i u - 1)) - 1 - (-(L : ℤ) - 1)
            = c - 1 + L - j.val - (i.val : ℤ) by unfold hd; ring] at hw
        exact hw
      have hs := qs_nonneg (L := L) hQ i u
      calc qs n L Q i u * |ec n L Q c i u|
          ≤ qs n L Q i u * ∑ j, ∑ v, ql n L Q j v
              * (if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hle hs
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (qs_le hQ i u) ?_
            exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun v _ =>
              mul_nonneg (ql_nonneg hQ j v) (by split_ifs <;> norm_num)
    · rw [qs_of_long hiu, zero_mul]
      exact mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun v _ => mul_nonneg (ql_nonneg hQ j v) (by split_ifs <;> norm_num))
  calc ∑ i, ∑ u, qs n L Q i u * |ec n L Q c i u|
      ≤ ∑ i, ∑ u, Q i u * ∑ j, ∑ v, ql n L Q j v
          * (if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => hpt i u
    _ = ∑ j, ∑ v, ql n L Q j v * ∑ i : ZMod n,
          (if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0) :=
        sum_rows_mul hQ (ql n L Q) fun j v i =>
          if (c - 1 + L - j.val - (i.val : ℤ)) % n < (2 * L : ℕ) then (1 : ℝ) else 0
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

theorem shortCost_ge_bandCol (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (hL1 : 1 ≤ L)
    (hL : 2 * L + 1 ≤ a) : bandCol n a L Q - 4 * L * wl n L Q ≤ shortCost n a L Q := by
  have hLn : 2 * L ≤ n := by have := P.two_a; omega
  have hpt : ∀ i u : ZMod n,
      qs n L Q i u * |phiS n L Q (0 - hd n i u) + arc n i u - 1|
        + qs n L Q i u * |phiS n L Q ((a : ℤ) - hd n i u) + arc n i u - 1|
        - qs n L Q i u * |ec n L Q 0 i u| - qs n L Q i u * |ec n L Q a i u|
      ≤ ∑ j, ∑ v, qs n L Q i u * qs n L Q j v * |(abar n a i j : ℝ) - bbar n a u v| := by
    intro i u
    have hs := qs_nonneg (L := L) hQ i u
    have hc : ∀ c : ℤ, |phiS n L Q (c - hd n i u) + arc n i u - 1| - |ec n L Q c i u|
        ≤ ∑ j, ∑ v, qs n L Q j v * |(npair n c i u j v : ℝ)| := by
      intro c
      have h1 : |∑ j, ∑ v, qs n L Q j v * (npair n c i u j v : ℝ)|
          ≤ ∑ j, ∑ v, qs n L Q j v * |(npair n c i u j v : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (qs_nonneg hQ j v)]
      rw [short_band_decomp_col hQ c i u] at h1
      have h2 := abs_sub_abs_le_abs_sub (phiS n L Q (c - hd n i u) + arc n i u - 1)
        (ec n L Q c i u)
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
  have w0 := window_col (L := L) hQ hL1 hLn 0
  have wa := window_col (L := L) hQ hL1 hLn a
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  unfold bandCol bandColAt shortCost
  linarith

theorem pcol_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) : 0 ≤ pcol n L Q u :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact qs_nonneg hQ i u
    · exact le_rfl

theorem pcol_le_mcol (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) :
    pcol n L Q u ≤ mcol n L Q u :=
  Finset.sum_le_sum fun i _ => by
    split_ifs
    · exact le_rfl
    · exact qs_nonneg hQ i u

theorem mcol_add (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) :
    mcol n L Q u + ∑ i, ql n L Q i u = 1 := by
  have h := sum_col_of_mem_doublyStochastic hQ u
  have e : ∑ i, Q i u = ∑ i, (qs n L Q i u + ql n L Q i u) :=
    Finset.sum_congr rfl fun i _ => (qs_add_ql i u).symm
  rw [e, Finset.sum_add_distrib] at h
  exact h

theorem sum_ql_col_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) :
    0 ≤ ∑ i, ql n L Q i u :=
  Finset.sum_nonneg fun i _ => ql_nonneg hQ i u

theorem mcol_le_one (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) : mcol n L Q u ≤ 1 := by
  have h1 := mcol_add (L := L) hQ u
  have h2 := sum_ql_col_nonneg (L := L) hQ u
  linarith

theorem wl_eq_col : wl n L Q = ∑ u, ∑ i, ql n L Q i u := by
  unfold wl; exact Finset.sum_comm

theorem col_minorant (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) (Φ : ℝ) :
    pcol n L Q u * Φ + (mcol n L Q u - pcol n L Q u) * (1 - Φ) + tcol n L Q u
      ≤ ∑ i, qs n L Q i u * |Φ + arc n i u - 1| := by
  have hpt : ∀ i : ZMod n,
      (if 1 ≤ arc n i u then qs n L Q i u else 0) * Φ
        + (qs n L Q i u - (if 1 ≤ arc n i u then qs n L Q i u else 0)) * (1 - Φ)
        + qs n L Q i u * (tau n i u : ℝ)
      ≤ qs n L Q i u * |Φ + arc n i u - 1| := by
    intro i
    have hs := qs_nonneg (L := L) hQ i u
    unfold tau
    split_ifs
    · have h1 := mul_le_mul_of_nonneg_left (le_abs_self (Φ + (arc n i u : ℝ) - 1)) hs
      push_cast
      nlinarith [h1]
    · have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Φ + (arc n i u : ℝ) - 1)) hs
      push_cast
      nlinarith [h1]
  have h1 : pcol n L Q u * Φ = ∑ i, (if 1 ≤ arc n i u then qs n L Q i u else 0) * Φ := by
    unfold pcol
    rw [Finset.sum_mul]
  have h2 : (mcol n L Q u - pcol n L Q u) * (1 - Φ)
      = ∑ i, (qs n L Q i u - (if 1 ≤ arc n i u then qs n L Q i u else 0)) * (1 - Φ) := by
    unfold mcol pcol
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have h3 : tcol n L Q u = ∑ i, qs n L Q i u * (tau n i u : ℝ) := rfl
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hpt i

theorem phiS_add_mul (y k : ℤ) : phiS n L Q (y + n * k) = phiS n L Q y := by
  unfold phiS
  simp only [cr_add_mul]

theorem reflect_step_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u : ZMod n) (c : ℤ) :
    pcol n L Q u * phiS n L Q u.val
        + (mcol n L Q u - pcol n L Q u) * (1 - phiS n L Q u.val)
        - |phiL n L Q (c - u.val) - phiL n L Q u.val|
      ≤ pcol n L Q u * phiS n L Q (c - u.val)
        + (mcol n L Q u - pcol n L Q u) * (1 - phiS n L Q (c - u.val)) := by
  have h1 := phiS_add_phiL (L := L) hQ (c - u.val)
  have h2 := phiS_add_phiL (L := L) hQ (u.val : ℤ)
  have hp := pcol_nonneg (L := L) hQ u
  have hpm := pcol_le_mcol (L := L) hQ u
  have hm := mcol_le_one (L := L) hQ u
  generalize hx : phiL n L Q (c - u.val) - phiL n L Q (u.val : ℤ) = x
  have hs1 : phiS n L Q (c - u.val) = phiS n L Q (u.val : ℤ) - x := by linarith
  rw [hs1]
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  nlinarith [mul_nonneg (show 0 ≤ 1 + (2 * pcol n L Q u - mcol n L Q u) by linarith)
      (show 0 ≤ |x| - x by linarith),
    mul_nonneg (show 0 ≤ 1 - (2 * pcol n L Q u - mcol n L Q u) by linarith)
      (show 0 ≤ |x| + x by linarith)]

theorem cr_target_eq_one (j v : ZMod n) (h : 1 ≤ arc n j v) : cr n v.val j v = 1 := by
  have hr : -(n : ℤ) < 2 * arc n j v ∧ 2 * arc n j v ≤ n := lift_range (v - j)
  have hn := npos (n := n)
  have he := hd_eq j v
  show ncnt n v.val j.val ((j.val : ℤ) + arc n j v) = 1
  rw [ncnt_of_nonneg _ _ _ (by omega) (by omega)]
  have hmod : ((v.val : ℤ) - j.val - 1) % n = arc n j v - 1 := by
    have e : (v.val : ℤ) - j.val - 1 = (arc n j v - 1) + n * (-winding n j v) := by
      unfold hd at he; linarith
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, ite_eq_left (by omega)]

theorem sum_abs_cr_sub_colInd (j v : ZMod n) :
    ∑ u : ZMod n, |cr n u.val j v - colInd n u j v| = tau n j v := by
  have hr : -(n : ℤ) < 2 * arc n j v ∧ 2 * arc n j v ≤ n := lift_range (v - j)
  have hrn : |arc n j v| ≤ n := abs_lift_le_n _
  unfold tau
  by_cases h : 1 ≤ arc n j v
  · rw [ite_eq_left h]
    have hpt : ∀ u : ZMod n, |cr n u.val j v - colInd n u j v|
        = cr n u.val j v - (if v = u then 1 else 0) := by
      intro u
      have hc : cr n u.val j v
          = if ((u.val : ℤ) - j.val - 1) % n < arc n j v then 1 else 0 := by
        show ncnt n u.val j.val ((j.val : ℤ) + arc n j v) = _
        exact ncnt_of_nonneg _ _ _ (by omega) (by omega)
      unfold colInd
      by_cases hvu : v = u
      · subst hvu
        rw [cr_target_eq_one j v h, ite_eq_left (show v = v ∧ 1 ≤ arc n j v from ⟨rfl, h⟩),
          ite_eq_left rfl, sub_self, abs_zero]
      · rw [ite_eq_right (fun hh : v = u ∧ 1 ≤ arc n j v => hvu hh.1), ite_eq_right hvu,
          sub_zero, hc]
        split_ifs <;> simp
    have hsum : ∑ u : ZMod n, cr n u.val j v = arc n j v := by
      calc ∑ u : ZMod n, cr n u.val j v = hd n j v - j.val := sum_ncnt_c _ _
        _ = arc n j v := by unfold hd; ring
    rw [Finset.sum_congr rfl fun u _ => hpt u, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), hsum]
  · rw [ite_eq_right h]
    have hr0 : arc n j v ≤ 0 := by omega
    have hpt : ∀ u : ZMod n, |cr n u.val j v - colInd n u j v|
        = |ncnt n u.val j.val ((j.val : ℤ) + arc n j v)| := by
      intro u
      unfold colInd
      rw [ite_eq_right (fun hh : v = u ∧ 1 ≤ arc n j v => h hh.2), sub_zero]
      rfl
    rw [Finset.sum_congr rfl fun u _ => hpt u, sum_abs_ncnt_c _ _ hrn, abs_of_nonpos hr0]

theorem sum_abs_cr_sub_colInd_real (j v : ZMod n) :
    ∑ u : ZMod n, |(cr n u.val j v : ℝ) - (colInd n u j v : ℝ)| = (tau n j v : ℝ) := by
  have h := sum_abs_cr_sub_colInd (n := n) j v
  exact_mod_cast h

theorem pcol_eq_sum_colInd (u : ZMod n) :
    pcol n L Q u = ∑ j, ∑ v, qs n L Q j v * (colInd n u j v : ℝ) := by
  have hj : ∀ j : ZMod n, ∑ v, qs n L Q j v * (colInd n u j v : ℝ)
      = if 1 ≤ arc n j u then qs n L Q j u else 0 := by
    intro j
    have e : ∀ v, qs n L Q j v * (colInd n u j v : ℝ)
        = if v = u then (if 1 ≤ arc n j v then qs n L Q j v else 0) else 0 := by
      intro v
      unfold colInd
      by_cases hvu : v = u
      · rw [ite_eq_left hvu]
        by_cases h1 : 1 ≤ arc n j v
        · rw [ite_eq_left (show v = u ∧ 1 ≤ arc n j v from ⟨hvu, h1⟩), ite_eq_left h1,
            Int.cast_one, mul_one]
        · rw [ite_eq_right (fun hh : v = u ∧ 1 ≤ arc n j v => h1 hh.2), ite_eq_right h1,
            Int.cast_zero, mul_zero]
      · rw [ite_eq_right (fun hh : v = u ∧ 1 ≤ arc n j v => hvu hh.1), ite_eq_right hvu,
          Int.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun j _ => hj j]
  rfl

theorem sum_abs_phiS_sub_pcol (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    ∑ u : ZMod n, |phiS n L Q u.val - pcol n L Q u| ≤ ∑ i : ZMod n, trow n L Q i := by
  have hpt : ∀ u : ZMod n, |phiS n L Q u.val - pcol n L Q u|
      ≤ ∑ j, ∑ v, qs n L Q j v * |(cr n u.val j v : ℝ) - (colInd n u j v : ℝ)| := by
    intro u
    rw [pcol_eq_sum_colInd u]
    unfold phiS
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    exact le_of_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg (qs_nonneg hQ j v)])
  calc ∑ u : ZMod n, |phiS n L Q u.val - pcol n L Q u|
      ≤ ∑ u : ZMod n, ∑ j, ∑ v,
          qs n L Q j v * |(cr n u.val j v : ℝ) - (colInd n u j v : ℝ)| :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ j, ∑ v, qs n L Q j v
          * ∑ u : ZMod n, |(cr n u.val j v : ℝ) - (colInd n u j v : ℝ)| :=
        sum_comm3_mul (qs n L Q)
          fun u j v => |(cr n u.val j v : ℝ) - (colInd n u j v : ℝ)|
    _ = ∑ j, ∑ v, qs n L Q j v * (tau n j v : ℝ) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by
          rw [sum_abs_cr_sub_colInd_real]
    _ = ∑ i : ZMod n, trow n L Q i := rfl

theorem bandColAt_eq (c : ℤ) :
    bandColAt n L Q c = ∑ u, ∑ i, qs n L Q i u * |phiS n L Q (c - u.val) + arc n i u - 1| := by
  unfold bandColAt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hd_eq,
    show c - ((u.val : ℤ) + n * winding n i u) = (c - u.val) + n * (-winding n i u) by ring,
    phiS_add_mul]

theorem bandCol_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    (n : ℝ) + ∑ u, (2 * pcol n L Q u - 1) ^ 2 - 2 * wl n L Q - 4 * sigL n a L Q
      ≤ bandCol n a L Q := by
  have hc : ∀ c : ℤ,
      ∑ u : ZMod n, (pcol n L Q u * phiS n L Q u.val
          + (mcol n L Q u - pcol n L Q u) * (1 - phiS n L Q u.val) + tcol n L Q u)
        - ∑ y : ZMod n, |phiL n L Q (c - y.val) - phiL n L Q y.val|
      ≤ bandColAt n L Q c := by
    intro c
    rw [← Finset.sum_sub_distrib, bandColAt_eq]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 := col_minorant (L := L) hQ u (phiS n L Q (c - u.val))
    have h2 := reflect_step_col (L := L) hQ u c
    linarith
  have hrow : ∀ u : ZMod n,
      1 / 2 + (1 / 2) * (2 * pcol n L Q u - 1) ^ 2 - (∑ i, ql n L Q i u)
          - |phiS n L Q u.val - pcol n L Q u| + tcol n L Q u
        ≤ pcol n L Q u * phiS n L Q u.val
          + (mcol n L Q u - pcol n L Q u) * (1 - phiS n L Q u.val) + tcol n L Q u := by
    intro u
    have hp := pcol_nonneg (L := L) hQ u
    have hpm := pcol_le_mcol (L := L) hQ u
    have hmw := mcol_add (L := L) hQ u
    have hw := sum_ql_col_nonneg (L := L) hQ u
    have hx1 := le_abs_self (phiS n L Q u.val - pcol n L Q u)
    have hx2 := neg_abs_le (phiS n L Q u.val - pcol n L Q u)
    nlinarith [mul_nonneg (show 0 ≤ 1 - mcol n L Q u by linarith) hp,
      mul_nonneg (show 0 ≤ 1 + (2 * pcol n L Q u - mcol n L Q u) by linarith)
        (show 0 ≤ |phiS n L Q u.val - pcol n L Q u|
          + (phiS n L Q u.val - pcol n L Q u) by linarith),
      mul_nonneg (show 0 ≤ 1 - (2 * pcol n L Q u - mcol n L Q u) by linarith)
        (show 0 ≤ |phiS n L Q u.val - pcol n L Q u|
          - (phiS n L Q u.val - pcol n L Q u) by linarith)]
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (ZMod n))) => hrow u
  rw [sum_row_split (fun u => (2 * pcol n L Q u - 1) ^ 2) (fun u => ∑ i, ql n L Q i u)
    (fun u => |phiS n L Q u.val - pcol n L Q u|) (fun u => tcol n L Q u)] at hsum
  have hδ := sum_abs_phiS_sub_pcol (L := L) hQ
  have hT : ∑ u, tcol n L Q u = ∑ i, trow n L Q i := by
    unfold tcol trow; exact Finset.sum_comm
  have hW : ∑ u, ∑ i, ql n L Q i u = wl n L Q := wl_eq_col.symm
  have h0 := hc 0
  have ha := hc (a : ℤ)
  have hrefl := reflect_phiL (L := L) P hQ
  unfold bandCol
  linarith

end B0035
