module

public import B0035.Basic
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

section

variable {n : ℕ}

theorem ncnt_shift (c x y t : ℤ) : ncnt n c (x + t) (y + t) = ncnt n (c - t) x y := by
  unfold ncnt
  rw [show y + t - c = y - (c - t) by ring, show x + t - c = x - (c - t) by ring]

theorem fZ_sub (a : ℕ) (x y : ℤ) : fZ n a y - fZ n a x = ncnt n 0 x y - ncnt n a x y := by
  unfold fZ ncnt; simp only [sub_zero]; ring

end

variable {n : ℕ} [NeZero n]

theorem ncnt_of_nonneg (c x ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ n) :
    ncnt n c x (x + ρ) = if (c - x - 1) % n < ρ then 1 else 0 := by
  have hn := npos (n := n)
  obtain ⟨q, r, hz, hr0, hr1, -, hmod⟩ := exists_ediv_emod hn (c - x - 1)
  rw [hmod]
  unfold ncnt
  rw [(ediv_emod_of hn (z := x - c) (q := -q - 1) (r := n - r - 1) (by linarith) (by omega)
    (by omega)).1]
  split_ifs with h
  · rw [(ediv_emod_of hn (z := x + ρ - c) (q := -q) (r := ρ - r - 1) (by linarith) (by omega)
      (by omega)).1]
    ring
  · rw [(ediv_emod_of hn (z := x + ρ - c) (q := -q - 1) (r := n - r - 1 + ρ) (by linarith)
      (by omega) (by omega)).1]
    ring

theorem ncnt_of_nonpos (c x ρ : ℤ) (h0 : ρ ≤ 0) (h1 : -ρ ≤ n) :
    ncnt n c x (x + ρ) = if (x - c) % n < -ρ then -1 else 0 := by
  have hn := npos (n := n)
  obtain ⟨q, r, hz, hr0, hr1, hdiv, hmod⟩ := exists_ediv_emod hn (x - c)
  rw [hmod]
  unfold ncnt
  rw [hdiv]
  split_ifs with h
  · rw [(ediv_emod_of hn (z := x + ρ - c) (q := q - 1) (r := r + ρ + n) (by linarith) (by omega)
      (by omega)).1]
    ring
  · rw [(ediv_emod_of hn (z := x + ρ - c) (q := q) (r := r + ρ) (by linarith) (by omega)
      (by omega)).1]
    ring

theorem ncnt_mul_eq_zero {a : ℕ} (P : Params n a) (x y : ℤ) (h : |y - x| ≤ a) :
    ncnt n 0 x y * ncnt n a x y = 0 := by
  have hn := npos (n := n)
  have h2a : 2 * (a : ℤ) ≤ n := by exact_mod_cast P.two_a
  have ha0 : (0 : ℤ) ≤ a := by positivity
  obtain ⟨ρ, rfl⟩ : ∃ ρ, y = x + ρ := ⟨y - x, by ring⟩
  rw [add_sub_cancel_left] at h
  rcases le_total 0 ρ with h0 | h0
  · have hρ : ρ ≤ a := le_trans (le_abs_self ρ) h
    rw [ncnt_of_nonneg 0 x ρ h0 (by omega), ncnt_of_nonneg (a : ℤ) x ρ h0 (by omega)]
    obtain ⟨q, r, hz, hr0, hr1, -, hmod⟩ := exists_ediv_emod hn (0 - x - 1)
    rw [hmod]
    by_cases hr : r < ρ
    · have e : ((a : ℤ) - x - 1) % n = r + a :=
        (ediv_emod_of hn (z := a - x - 1) (q := q) (r := r + a) (by linarith) (by omega)
          (by omega)).2
      rw [e, ite_eq_left hr, ite_eq_right (not_lt.mpr (by omega))]
      ring
    · rw [ite_eq_right hr]
      ring
  · have hρ : -ρ ≤ a := le_trans (neg_le_abs ρ) h
    rw [ncnt_of_nonpos 0 x ρ h0 (by omega), ncnt_of_nonpos (a : ℤ) x ρ h0 (by omega)]
    obtain ⟨q, r, hz, hr0, hr1, -, hmod⟩ := exists_ediv_emod hn (x - 0)
    rw [hmod]
    by_cases hr : r < -ρ
    · have e : (x - (a : ℤ)) % n = r - a + n :=
        (ediv_emod_of hn (z := x - a) (q := q - 1) (r := r - a + n) (by linarith) (by omega)
          (by omega)).2
      rw [e, ite_eq_left hr, ite_eq_right (not_lt.mpr (by omega))]
      ring
    · rw [ite_eq_right hr]
      ring

theorem hermite_identity (X : ℤ) : ∑ h : ZMod n, ((h.val : ℤ) + X) / n = X := by
  rw [sum_zmod_val (fun k : ℕ => ((k : ℤ) + X) / n)]
  have e : ∀ k : ℕ, ((k : ℤ) + X) / n = (X + k) / n := fun k => by rw [add_comm]
  simp only [e]
  exact Int.sum_range_add_ediv X (Nat.pos_of_ne_zero (NeZero.ne n))

theorem lift_cast (x : ZMod n) : ((lift n x : ℤ) : ZMod n) = x := by
  unfold lift
  split_ifs
  · exact cast_val x
  · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, ZMod.natCast_zmod_val]

theorem lift_range (x : ZMod n) : -(n : ℤ) < 2 * lift n x ∧ 2 * lift n x ≤ n := by
  have := ZMod.val_lt x
  unfold lift
  split_ifs with h <;> constructor <;> omega

end B0035
