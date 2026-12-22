module

public import B0035.Reflection
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def prow (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (i : ZMod n) : ℝ :=
  ∑ u, if 1 ≤ arc n i u then qs n L Q i u else 0

def mrow (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (i : ZMod n) : ℝ :=
  ∑ u, qs n L Q i u

def tau (n : ℕ) (i u : ZMod n) : ℤ := if 1 ≤ arc n i u then arc n i u - 1 else -arc n i u

def trow (n L : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) (i : ZMod n) : ℝ :=
  ∑ u, qs n L Q i u * (tau n i u : ℝ)

def rowInd (n : ℕ) (i j v : ZMod n) : ℤ := if j = i ∧ 1 ≤ arc n j v then 1 else 0

end

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem prow_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) : 0 ≤ prow n L Q i :=
  Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact qs_nonneg hQ i u
    · exact le_rfl

theorem prow_le_mrow (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) :
    prow n L Q i ≤ mrow n L Q i :=
  Finset.sum_le_sum fun u _ => by
    split_ifs
    · exact le_rfl
    · exact qs_nonneg hQ i u

theorem mrow_add (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) :
    mrow n L Q i + ∑ u, ql n L Q i u = 1 := by
  have h := sum_row_of_mem_doublyStochastic hQ i
  have e : ∑ u, Q i u = ∑ u, (qs n L Q i u + ql n L Q i u) :=
    Finset.sum_congr rfl fun u _ => (qs_add_ql i u).symm
  rw [e, Finset.sum_add_distrib] at h
  exact h

theorem sum_ql_row_nonneg (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) :
    0 ≤ ∑ u, ql n L Q i u :=
  Finset.sum_nonneg fun u _ => ql_nonneg hQ i u

theorem mrow_le_one (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) : mrow n L Q i ≤ 1 := by
  have h1 := mrow_add (L := L) hQ i
  have h2 := sum_ql_row_nonneg (L := L) hQ i
  linarith

theorem row_minorant (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) (Φ : ℝ) :
    prow n L Q i * Φ + (mrow n L Q i - prow n L Q i) * (1 - Φ) + trow n L Q i
      ≤ ∑ u, qs n L Q i u * |Φ + arc n i u - 1| := by
  have hpt : ∀ u : ZMod n,
      (if 1 ≤ arc n i u then qs n L Q i u else 0) * Φ
        + (qs n L Q i u - (if 1 ≤ arc n i u then qs n L Q i u else 0)) * (1 - Φ)
        + qs n L Q i u * (tau n i u : ℝ)
      ≤ qs n L Q i u * |Φ + arc n i u - 1| := by
    intro u
    have hs := qs_nonneg (L := L) hQ i u
    unfold tau
    split_ifs
    · have h1 := mul_le_mul_of_nonneg_left (le_abs_self (Φ + (arc n i u : ℝ) - 1)) hs
      push_cast
      nlinarith [h1]
    · have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (Φ + (arc n i u : ℝ) - 1)) hs
      push_cast
      nlinarith [h1]
  have h1 : prow n L Q i * Φ = ∑ u, (if 1 ≤ arc n i u then qs n L Q i u else 0) * Φ := by
    unfold prow
    rw [Finset.sum_mul]
  have h2 : (mrow n L Q i - prow n L Q i) * (1 - Φ)
      = ∑ u, (qs n L Q i u - (if 1 ≤ arc n i u then qs n L Q i u else 0)) * (1 - Φ) := by
    unfold mrow prow
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have h3 : trow n L Q i = ∑ u, qs n L Q i u * (tau n i u : ℝ) := rfl
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => hpt u

theorem cr_add_mul (y k : ℤ) (j v : ZMod n) : cr n (y + n * k) j v = cr n y j v := by
  unfold cr
  exact ncnt_add_mul y _ _ k

theorem phiL_add_mul (y k : ℤ) : phiL n L Q (y + n * k) = phiL n L Q y := by
  unfold phiL
  simp only [cr_add_mul]

theorem sum_reflect_shift (c : ℤ) :
    ∑ i : ZMod n, |phiL n L Q (c - ((i.val : ℤ) + 1)) - phiL n L Q ((i.val : ℤ) + 1)|
      = ∑ y : ZMod n, |phiL n L Q (c - y.val) - phiL n L Q y.val| :=
  sum_periodic_add (fun t : ℤ => |phiL n L Q (c - t) - phiL n L Q t|) (fun t k => by
    show |phiL n L Q (c - (t + (n : ℤ) * k)) - phiL n L Q (t + (n : ℤ) * k)|
      = |phiL n L Q (c - t) - phiL n L Q t|
    rw [show c - (t + (n : ℤ) * k) = (c - t) + (n : ℤ) * (-k) by ring, phiL_add_mul,
      phiL_add_mul]) 1

theorem reflect_step (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i : ZMod n) (c : ℤ) :
    prow n L Q i * phiS n L Q ((i.val : ℤ) + 1)
        + (mrow n L Q i - prow n L Q i) * (1 - phiS n L Q ((i.val : ℤ) + 1))
        - |phiL n L Q (c - ((i.val : ℤ) + 1)) - phiL n L Q ((i.val : ℤ) + 1)|
      ≤ prow n L Q i * phiS n L Q (c - i.val - 1)
        + (mrow n L Q i - prow n L Q i) * (1 - phiS n L Q (c - i.val - 1)) := by
  have h1 := phiS_add_phiL (L := L) hQ (c - i.val - 1)
  have h2 := phiS_add_phiL (L := L) hQ ((i.val : ℤ) + 1)
  have hp := prow_nonneg (L := L) hQ i
  have hpm := prow_le_mrow (L := L) hQ i
  have hm := mrow_le_one (L := L) hQ i
  rw [show c - ((i.val : ℤ) + 1) = c - i.val - 1 by ring]
  generalize hx : phiL n L Q (c - i.val - 1) - phiL n L Q ((i.val : ℤ) + 1) = x
  have hs1 : phiS n L Q (c - i.val - 1) = phiS n L Q ((i.val : ℤ) + 1) - x := by linarith
  rw [hs1]
  have hx1 := le_abs_self x
  have hx2 := neg_le_abs x
  nlinarith [mul_nonneg (show 0 ≤ 1 + (2 * prow n L Q i - mrow n L Q i) by linarith)
      (show 0 ≤ |x| - x by linarith),
    mul_nonneg (show 0 ≤ 1 - (2 * prow n L Q i - mrow n L Q i) by linarith)
      (show 0 ≤ |x| + x by linarith)]

omit [NeZero n] in
theorem ncnt_succ (c x y : ℤ) : ncnt n (c + 1) x y = ncnt n c (x - 1) (y - 1) := by
  unfold ncnt
  rw [show y - (c + 1) = y - 1 - c by ring, show x - (c + 1) = x - 1 - c by ring]

theorem sum_ncnt_c_succ (x y : ℤ) : ∑ c : ZMod n, ncnt n ((c.val : ℤ) + 1) x y = y - x := by
  simp only [ncnt_succ]
  rw [sum_ncnt_c]
  ring

theorem sum_abs_ncnt_c_succ (x ρ : ℤ) (h : |ρ| ≤ n) :
    ∑ c : ZMod n, |ncnt n ((c.val : ℤ) + 1) x (x + ρ)| = |ρ| := by
  simp only [ncnt_succ]
  rw [show x + ρ - 1 = x - 1 + ρ by ring]
  exact sum_abs_ncnt_c (x - 1) ρ h

theorem sum_abs_cr_sub_rowInd (j v : ZMod n) :
    ∑ i : ZMod n, |cr n ((i.val : ℤ) + 1) j v - rowInd n i j v| = tau n j v := by
  have hr : -(n : ℤ) < 2 * arc n j v ∧ 2 * arc n j v ≤ n := lift_range (v - j)
  have hrn : |arc n j v| ≤ n := abs_lift_le_n _
  unfold tau
  by_cases h : 1 ≤ arc n j v
  · rw [ite_eq_left h]
    have hpt : ∀ i : ZMod n, |cr n ((i.val : ℤ) + 1) j v - rowInd n i j v|
        = cr n ((i.val : ℤ) + 1) j v - (if j = i then 1 else 0) := by
      intro i
      have hc : cr n ((i.val : ℤ) + 1) j v
          = if ((i.val : ℤ) + 1 - j.val - 1) % n < arc n j v then 1 else 0 := by
        show ncnt n ((i.val : ℤ) + 1) j.val ((j.val : ℤ) + arc n j v) = _
        exact ncnt_of_nonneg _ _ _ (by omega) (by omega)
      unfold rowInd
      by_cases hji : j = i
      · subst hji
        have h0 : ((j.val : ℤ) + 1 - j.val - 1) % n < arc n j v := by
          rw [show (j.val : ℤ) + 1 - j.val - 1 = 0 by ring, Int.zero_emod]
          omega
        rw [hc, ite_eq_left h0, ite_eq_left (show j = j ∧ 1 ≤ arc n j v from ⟨rfl, h⟩),
          ite_eq_left rfl, sub_self, abs_zero]
      · rw [ite_eq_right (fun hh : j = i ∧ 1 ≤ arc n j v => hji hh.1), ite_eq_right hji,
          sub_zero, hc]
        split_ifs <;> simp
    have hsum : ∑ i : ZMod n, cr n ((i.val : ℤ) + 1) j v = arc n j v := by
      calc ∑ i : ZMod n, cr n ((i.val : ℤ) + 1) j v = hd n j v - j.val := sum_ncnt_c_succ _ _
        _ = arc n j v := by unfold hd; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), hsum]
  · rw [ite_eq_right h]
    have hr0 : arc n j v ≤ 0 := by omega
    have hpt : ∀ i : ZMod n, |cr n ((i.val : ℤ) + 1) j v - rowInd n i j v|
        = |ncnt n ((i.val : ℤ) + 1) j.val ((j.val : ℤ) + arc n j v)| := by
      intro i
      unfold rowInd
      rw [ite_eq_right (fun hh : j = i ∧ 1 ≤ arc n j v => h hh.2), sub_zero]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hpt i, sum_abs_ncnt_c_succ _ _ hrn, abs_of_nonpos hr0]

theorem sum_abs_cr_sub_rowInd_real (j v : ZMod n) :
    ∑ i : ZMod n, |(cr n ((i.val : ℤ) + 1) j v : ℝ) - (rowInd n i j v : ℝ)| = (tau n j v : ℝ) := by
  have h := sum_abs_cr_sub_rowInd (n := n) j v
  exact_mod_cast h

theorem prow_eq_sum_rowInd (i : ZMod n) :
    prow n L Q i = ∑ j, ∑ v, qs n L Q j v * (rowInd n i j v : ℝ) := by
  have hj : ∀ j : ZMod n, ∑ v, qs n L Q j v * (rowInd n i j v : ℝ)
      = if j = i then prow n L Q j else 0 := by
    intro j
    by_cases hji : j = i
    · rw [ite_eq_left hji]
      unfold prow
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold rowInd
      by_cases h1 : 1 ≤ arc n j v
      · rw [ite_eq_left (show j = i ∧ 1 ≤ arc n j v from ⟨hji, h1⟩), ite_eq_left h1,
          Int.cast_one, mul_one]
      · rw [ite_eq_right (fun hh : j = i ∧ 1 ≤ arc n j v => h1 hh.2), ite_eq_right h1,
          Int.cast_zero, mul_zero]
    · rw [ite_eq_right hji]
      refine Finset.sum_eq_zero fun v _ => ?_
      unfold rowInd
      rw [ite_eq_right (fun hh : j = i ∧ 1 ≤ arc n j v => hji hh.1), Int.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem sum_abs_phiS_sub_prow (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    ∑ i : ZMod n, |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i| ≤ ∑ i : ZMod n, trow n L Q i := by
  have hpt : ∀ i : ZMod n, |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i|
      ≤ ∑ j, ∑ v, qs n L Q j v * |(cr n ((i.val : ℤ) + 1) j v : ℝ) - (rowInd n i j v : ℝ)| := by
    intro i
    rw [prow_eq_sum_rowInd i]
    unfold phiS
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    exact le_of_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg (qs_nonneg hQ j v)])
  calc ∑ i : ZMod n, |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i|
      ≤ ∑ i : ZMod n, ∑ j, ∑ v,
          qs n L Q j v * |(cr n ((i.val : ℤ) + 1) j v : ℝ) - (rowInd n i j v : ℝ)| :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ j, ∑ v, qs n L Q j v
          * ∑ i : ZMod n, |(cr n ((i.val : ℤ) + 1) j v : ℝ) - (rowInd n i j v : ℝ)| :=
        sum_comm3_mul (qs n L Q)
          fun i j v => |(cr n ((i.val : ℤ) + 1) j v : ℝ) - (rowInd n i j v : ℝ)|
    _ = ∑ j, ∑ v, qs n L Q j v * (tau n j v : ℝ) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by
          rw [sum_abs_cr_sub_rowInd_real]
    _ = ∑ i : ZMod n, trow n L Q i := rfl

theorem sum_row_split (z2 w d t : ZMod n → ℝ) :
    ∑ i, (1 / 2 + (1 / 2) * z2 i - w i - d i + t i)
      = (n : ℝ) / 2 + (1 / 2) * ∑ i, z2 i - ∑ i, w i - ∑ i, d i + ∑ i, t i := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem bandRow_ge (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    (n : ℝ) + ∑ i, (2 * prow n L Q i - 1) ^ 2 - 2 * wl n L Q - 4 * sigL n a L Q
      ≤ bandRow n a L Q := by
  have hc : ∀ c : ℤ,
      ∑ i : ZMod n, (prow n L Q i * phiS n L Q ((i.val : ℤ) + 1)
          + (mrow n L Q i - prow n L Q i) * (1 - phiS n L Q ((i.val : ℤ) + 1)) + trow n L Q i)
        - ∑ y : ZMod n, |phiL n L Q (c - y.val) - phiL n L Q y.val|
      ≤ bandRowAt n L Q c := by
    intro c
    rw [← sum_reflect_shift c, ← Finset.sum_sub_distrib]
    unfold bandRowAt
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := row_minorant (L := L) hQ i (phiS n L Q (c - i.val - 1))
    have h2 := reflect_step (L := L) hQ i c
    linarith
  have hrow : ∀ i : ZMod n,
      1 / 2 + (1 / 2) * (2 * prow n L Q i - 1) ^ 2 - (∑ u, ql n L Q i u)
          - |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i| + trow n L Q i
        ≤ prow n L Q i * phiS n L Q ((i.val : ℤ) + 1)
          + (mrow n L Q i - prow n L Q i) * (1 - phiS n L Q ((i.val : ℤ) + 1))
          + trow n L Q i := by
    intro i
    have hp := prow_nonneg (L := L) hQ i
    have hpm := prow_le_mrow (L := L) hQ i
    have hmw := mrow_add (L := L) hQ i
    have hw := sum_ql_row_nonneg (L := L) hQ i
    have hx1 := le_abs_self (phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i)
    have hx2 := neg_le_abs (phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i)
    nlinarith [mul_nonneg (show 0 ≤ 1 - mrow n L Q i by linarith) hp,
      mul_nonneg (show 0 ≤ 1 + (2 * prow n L Q i - mrow n L Q i) by linarith)
        (show 0 ≤ |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i|
          + (phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i) by linarith),
      mul_nonneg (show 0 ≤ 1 - (2 * prow n L Q i - mrow n L Q i) by linarith)
        (show 0 ≤ |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i|
          - (phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i) by linarith)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) => hrow i
  rw [sum_row_split (fun i => (2 * prow n L Q i - 1) ^ 2) (fun i => ∑ u, ql n L Q i u)
    (fun i => |phiS n L Q ((i.val : ℤ) + 1) - prow n L Q i|) (fun i => trow n L Q i)] at hsum
  have hδ := sum_abs_phiS_sub_prow (L := L) hQ
  have hW : ∑ i, ∑ u, ql n L Q i u = wl n L Q := rfl
  have h0 := hc 0
  have ha := hc (a : ℤ)
  have hrefl := reflect_phiL (L := L) P hQ
  unfold bandRow
  linarith

end B0035
