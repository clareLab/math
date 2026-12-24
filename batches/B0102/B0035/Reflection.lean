module

public import B0035.Band
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a L : ℕ} [NeZero n] {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem neg_sub_one_ediv (z : ℤ) : (-z - 1) / (n : ℤ) = -(z / n) - 1 := by
  have hn := npos (n := n)
  obtain ⟨q, r, hz, hr0, hr1, hdiv, -⟩ := exists_ediv_emod hn z
  rw [hdiv]
  exact (ediv_emod_of hn (z := -z - 1) (q := -q - 1) (r := n - r - 1) (by linarith) (by omega)
    (by omega)).1

theorem ncnt_reflect (c y x r : ℤ) :
    ncnt n (c - y) x (x + r) = ncnt n y (c - x - r - 1) (c - x - 1) := by
  unfold ncnt
  rw [show c - x - 1 - y = -(x + y - c) - 1 by ring,
    show c - x - r - 1 - y = -(x + r + y - c) - 1 by ring, neg_sub_one_ediv, neg_sub_one_ediv,
    show x + r - (c - y) = x + r + y - c by ring, show x - (c - y) = x + y - c by ring]
  ring

theorem exists_shift (z : ℤ) : ∃ k : ℤ, z = lift n (z : ZMod n) + n * k := by
  have h : (n : ℤ) ∣ z - lift n (z : ZMod n) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, lift_cast, sub_self]
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩

theorem abs_lift_le (x : ZMod n) : |lift n x| ≤ x.val ∧ |lift n x| ≤ n - x.val := by
  have := ZMod.val_lt x
  unfold lift
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    constructor <;> omega
  · rw [abs_of_neg (by omega)]
    constructor <;> omega

theorem abs_lift_le_n (x : ZMod n) : |lift n x| ≤ n := by
  have := lift_range x
  rw [abs_le]
  constructor <;> omega

theorem circle_ineq {a : ℕ} (P : Params n a) (w : ℤ) :
    |lift n ((-w : ℤ) : ZMod n)| + |lift n (((a : ℤ) - w : ℤ) : ZMod n)| ≤ n - a := by
  have hn := npos (n := n)
  have h2a : 2 * (a : ℤ) ≤ n := by exact_mod_cast P.two_a
  have ha0 : (0 : ℤ) < a := by exact_mod_cast P.a_pos
  obtain ⟨q, W, hw, hW0, hW1, -, -⟩ := exists_ediv_emod hn w
  have h1 := abs_lift_le ((-w : ℤ) : ZMod n)
  have h2 := abs_lift_le (((a : ℤ) - w : ℤ) : ZMod n)
  rw [ZMod.val_intCast] at h1 h2
  rcases eq_or_lt_of_le hW0 with hW | hW
  · have e1 : (-w) % (n : ℤ) = 0 :=
      (ediv_emod_of hn (z := -w) (q := -q) (r := 0) (by linarith) le_rfl hn).2
    have e2 : ((a : ℤ) - w) % n = a :=
      (ediv_emod_of hn (z := a - w) (q := -q) (r := a) (by linarith) (by omega) (by omega)).2
    rw [e1] at h1
    rw [e2] at h2
    linarith [h1.1, h2.1]
  · by_cases hWa : W ≤ a
    · have e1 : (-w) % (n : ℤ) = n - W :=
        (ediv_emod_of hn (z := -w) (q := -q - 1) (r := n - W) (by linarith) (by omega)
          (by omega)).2
      have e2 : ((a : ℤ) - w) % n = a - W :=
        (ediv_emod_of hn (z := a - w) (q := -q) (r := a - W) (by linarith) (by omega)
          (by omega)).2
      rw [e1] at h1
      rw [e2] at h2
      linarith [h1.2, h2.1]
    · replace hWa : (a : ℤ) < W := not_le.mp hWa
      have e1 : (-w) % (n : ℤ) = n - W :=
        (ediv_emod_of hn (z := -w) (q := -q - 1) (r := n - W) (by linarith) (by omega)
          (by omega)).2
      have e2 : ((a : ℤ) - w) % n = a - W + n :=
        (ediv_emod_of hn (z := a - w) (q := -q - 1) (r := a - W + n) (by linarith) (by omega)
          (by omega)).2
      rw [e1] at h1
      rw [e2] at h2
      linarith [h1.1, h2.2]

theorem sum_abs_diff_le_len (x x' r : ℤ) (hr : |r| ≤ n) :
    ∑ y : ZMod n, |ncnt n y.val x' (x' + r) - ncnt n y.val x (x + r)| ≤ 2 * |r| := by
  calc ∑ y : ZMod n, |ncnt n y.val x' (x' + r) - ncnt n y.val x (x + r)|
      ≤ ∑ y : ZMod n, (|ncnt n y.val x' (x' + r)| + |ncnt n y.val x (x + r)|) :=
        Finset.sum_le_sum fun y _ => abs_sub _ _
    _ = 2 * |r| := by
        rw [Finset.sum_add_distrib, sum_abs_ncnt_c _ _ hr, sum_abs_ncnt_c _ _ hr]
        ring

theorem sum_abs_diff_le_shift (x δ r : ℤ) (hδ : |δ| ≤ n) :
    ∑ y : ZMod n, |ncnt n y.val (x + δ) (x + δ + r) - ncnt n y.val x (x + r)| ≤ 2 * |δ| := by
  have e : ∀ y : ZMod n, ncnt n y.val (x + δ) (x + δ + r) - ncnt n y.val x (x + r)
      = ncnt n y.val (x + r) (x + r + δ) - ncnt n y.val x (x + δ) := by
    intro y
    unfold ncnt
    rw [show x + δ + r - (y.val : ℤ) = x + r + δ - y.val by ring]
    ring
  calc ∑ y : ZMod n, |ncnt n y.val (x + δ) (x + δ + r) - ncnt n y.val x (x + r)|
      = ∑ y : ZMod n, |ncnt n y.val (x + r) (x + r + δ) - ncnt n y.val x (x + δ)| :=
        Finset.sum_congr rfl fun y _ => by rw [e]
    _ ≤ ∑ y : ZMod n, (|ncnt n y.val (x + r) (x + r + δ)| + |ncnt n y.val x (x + δ)|) :=
        Finset.sum_le_sum fun y _ => abs_sub _ _
    _ = 2 * |δ| := by
        rw [Finset.sum_add_distrib, sum_abs_ncnt_c _ _ hδ, sum_abs_ncnt_c _ _ hδ]
        ring

theorem reflect_window (x r c : ℤ) (hr : |r| ≤ n) :
    ∑ y : ZMod n, |ncnt n (c - y.val) x (x + r) - ncnt n y.val x (x + r)|
      ≤ 2 * min |r| |lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n)| := by
  obtain ⟨k, hk⟩ := exists_shift (n := n) (c - (2 * x + r + 1))
  have hδn := abs_lift_le_n ((c - (2 * x + r + 1) : ℤ) : ZMod n)
  have e : ∀ y : ZMod n, ncnt n (c - y.val) x (x + r)
      = ncnt n y.val (x + lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n))
          (x + lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n) + r) := by
    intro y
    rw [ncnt_reflect,
      show c - x - r - 1 = (x + lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n)) + n * k by linarith,
      show c - x - 1 = (x + lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n) + r) + n * k by linarith,
      ncnt_shift_mul]
  simp only [e]
  have h1 := sum_abs_diff_le_len (n := n) x
    (x + lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n)) r hr
  have h2 := sum_abs_diff_le_shift (n := n) x (lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n)) r hδn
  rcases min_choice |r| |lift n ((c - (2 * x + r + 1) : ℤ) : ZMod n)| with h | h <;> rw [h]
  · exact h1
  · exact h2

theorem reflect_arc_int {a : ℕ} (P : Params n a) (j v : ZMod n) :
    ∑ y : ZMod n, |cr n (0 - y.val) j v - cr n y.val j v|
      + ∑ y : ZMod n, |cr n ((a : ℤ) - y.val) j v - cr n y.val j v|
      ≤ 4 * min |arc n j v| a := by
  have h3a : (n : ℤ) ≤ 3 * a := by exact_mod_cast P.three_a
  have hr : |arc n j v| ≤ n := abs_lift_le_n _
  have h0 := reflect_window (n := n) j.val (arc n j v) 0 hr
  have ha := reflect_window (n := n) j.val (arc n j v) a hr
  have hc := circle_ineq P (2 * (j.val : ℤ) + arc n j v + 1)
  rw [show (0 : ℤ) - (2 * (j.val : ℤ) + arc n j v + 1) = -(2 * (j.val : ℤ) + arc n j v + 1)
    by ring] at h0
  unfold cr
  rw [show hd n j v = (j.val : ℤ) + arc n j v from rfl]
  have m1 := min_le_left |arc n j v| |lift n ((-(2 * (j.val : ℤ) + arc n j v + 1) : ℤ) : ZMod n)|
  have m2 := min_le_right |arc n j v| |lift n ((-(2 * (j.val : ℤ) + arc n j v + 1) : ℤ) : ZMod n)|
  have m3 := min_le_left |arc n j v|
    |lift n (((a : ℤ) - (2 * (j.val : ℤ) + arc n j v + 1) : ℤ) : ZMod n)|
  have m4 := min_le_right |arc n j v|
    |lift n (((a : ℤ) - (2 * (j.val : ℤ) + arc n j v + 1) : ℤ) : ZMod n)|
  rcases le_total |arc n j v| a with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem reflect_arc {a : ℕ} (P : Params n a) (j v : ZMod n) :
    ∑ y : ZMod n, |(cr n (0 - y.val) j v : ℝ) - cr n y.val j v|
      + ∑ y : ZMod n, |(cr n ((a : ℤ) - y.val) j v : ℝ) - cr n y.val j v|
      ≤ 4 * ((min |arc n j v| a : ℤ) : ℝ) := by
  have h := reflect_arc_int P j v
  exact_mod_cast h

theorem sum_comm3_mul (F : ZMod n → ZMod n → ℝ) (g : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ y, ∑ j, ∑ v, F j v * g y j v = ∑ j, ∑ v, F j v * ∑ y, g y j v := by
  calc ∑ y, ∑ j, ∑ v, F j v * g y j v = ∑ j, ∑ y, ∑ v, F j v * g y j v := Finset.sum_comm
    _ = ∑ j, ∑ v, ∑ y, F j v * g y j v := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ v, F j v * ∑ y, g y j v :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm

theorem reflect_phiL {a : ℕ} (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    ∑ y : ZMod n, |phiL n L Q (0 - y.val) - phiL n L Q y.val|
      + ∑ y : ZMod n, |phiL n L Q ((a : ℤ) - y.val) - phiL n L Q y.val|
      ≤ 4 * sigL n a L Q := by
  have key : ∀ c : ℤ, ∑ y : ZMod n, |phiL n L Q (c - y.val) - phiL n L Q y.val|
      ≤ ∑ j, ∑ v, ql n L Q j v * ∑ y : ZMod n, |(cr n (c - y.val) j v : ℝ) - cr n y.val j v| := by
    intro c
    calc ∑ y : ZMod n, |phiL n L Q (c - y.val) - phiL n L Q y.val|
        ≤ ∑ y : ZMod n, ∑ j, ∑ v, ql n L Q j v * |(cr n (c - y.val) j v : ℝ) - cr n y.val j v| := by
          refine Finset.sum_le_sum fun y _ => ?_
          unfold phiL
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          exact le_of_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg (ql_nonneg hQ j v)])
      _ = ∑ j, ∑ v, ql n L Q j v * ∑ y : ZMod n, |(cr n (c - y.val) j v : ℝ) - cr n y.val j v| :=
          sum_comm3_mul (ql n L Q) fun y j v => |(cr n (c - y.val) j v : ℝ) - cr n y.val j v|
  have h0 := key 0
  have ha := key a
  have hsum : ∑ j, ∑ v, ql n L Q j v
        * (∑ y : ZMod n, |(cr n (0 - y.val) j v : ℝ) - cr n y.val j v|
          + ∑ y : ZMod n, |(cr n ((a : ℤ) - y.val) j v : ℝ) - cr n y.val j v|)
      ≤ ∑ j, ∑ v, ql n L Q j v * (4 * ((min |arc n j v| a : ℤ) : ℝ)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (reflect_arc P j v) (ql_nonneg hQ j v)
  have e1 : ∑ j, ∑ v, ql n L Q j v
        * (∑ y : ZMod n, |(cr n (0 - y.val) j v : ℝ) - cr n y.val j v|
          + ∑ y : ZMod n, |(cr n ((a : ℤ) - y.val) j v : ℝ) - cr n y.val j v|)
      = ∑ j, ∑ v, ql n L Q j v * ∑ y : ZMod n, |(cr n (0 - y.val) j v : ℝ) - cr n y.val j v|
        + ∑ j, ∑ v, ql n L Q j v
          * ∑ y : ZMod n, |(cr n ((a : ℤ) - y.val) j v : ℝ) - cr n y.val j v| := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ j, ∑ v, ql n L Q j v * (4 * ((min |arc n j v| a : ℤ) : ℝ)) = 4 * sigL n a L Q := by
    unfold sigL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  linarith

end B0035
