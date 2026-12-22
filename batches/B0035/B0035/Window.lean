module

public import B0035.Identities
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n : ℕ} [NeZero n]

theorem ncnt_add_mul (c x y k : ℤ) : ncnt n (c + n * k) x y = ncnt n c x y := by
  have hn : (n : ℤ) ≠ 0 := (npos (n := n)).ne'
  unfold ncnt
  rw [show y - (c + n * k) = y - c + n * (-k) by ring,
    show x - (c + n * k) = x - c + n * (-k) by ring,
    Int.add_mul_ediv_left _ _ hn, Int.add_mul_ediv_left _ _ hn]
  ring

theorem ncnt_shift_mul (c x y k : ℤ) : ncnt n c (x + n * k) (y + n * k) = ncnt n c x y := by
  rw [ncnt_shift, show c - n * k = c + n * (-k) by ring, ncnt_add_mul]

theorem sum_periodic_add {M : Type*} [AddCommMonoid M] (F : ℤ → M)
    (hF : ∀ t k : ℤ, F (t + n * k) = F t) (t : ℤ) :
    ∑ i : ZMod n, F ((i.val : ℤ) + t) = ∑ i : ZMod n, F i.val := by
  have e : ∀ i : ZMod n, F ((i.val : ℤ) + t) = F ((i + (t : ZMod n)).val : ℤ) := by
    intro i
    have h1 : (((i + (t : ZMod n)).val : ℕ) : ℤ) = ((i.val : ℤ) + t) % n := by
      rw [← ZMod.val_intCast, Int.cast_add, cast_val]
    rw [h1, ← hF (((i.val : ℤ) + t) % n) (((i.val : ℤ) + t) / n),
      add_comm (((i.val : ℤ) + t) % n), Int.mul_ediv_add_emod]
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact Fintype.sum_equiv (Equiv.addRight (t : ZMod n)) _ _ fun i => by simp

theorem hermite_identity_neg (X : ℤ) : ∑ y : ZMod n, (X - (y.val : ℤ)) / n = X - n + 1 := by
  have e : ∀ y : ZMod n,
      (X - (y.val : ℤ)) / n = ((((-1 - y : ZMod n)).val : ℤ) + (X - n + 1)) / n := by
    intro y
    have hy := ZMod.val_lt y
    have h1 : ((((-1 - y : ZMod n)).val : ℕ) : ℤ) = n - 1 - y.val := by
      have hc : (((-1 - (y.val : ℤ) : ℤ) : ZMod n)) = -1 - y := by
        rw [Int.cast_sub, Int.cast_neg, Int.cast_one, cast_val]
      rw [← hc, ZMod.val_intCast]
      exact (ediv_emod_of npos (z := -1 - y.val) (q := -1) (r := n - 1 - y.val) (by ring)
        (by omega) (by omega)).2
    rw [h1]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun y _ => e y,
    Fintype.sum_equiv (Equiv.subLeft (-1 : ZMod n))
      (fun y => ((((-1 - y : ZMod n)).val : ℤ) + (X - n + 1)) / n)
      (fun y => ((y.val : ℤ) + (X - n + 1)) / n) (fun y => by simp)]
  exact hermite_identity (X - n + 1)

theorem sum_ncnt_c (x y : ℤ) : ∑ c : ZMod n, ncnt n c.val x y = y - x := by
  unfold ncnt
  rw [Finset.sum_sub_distrib, hermite_identity_neg, hermite_identity_neg]
  ring

theorem sum_abs_ncnt_c (x ρ : ℤ) (h : |ρ| ≤ n) :
    ∑ c : ZMod n, |ncnt n c.val x (x + ρ)| = |ρ| := by
  rcases le_total 0 ρ with h0 | h0
  · have e : ∀ c : ZMod n, |ncnt n c.val x (x + ρ)| = ncnt n c.val x (x + ρ) := by
      intro c
      rw [ncnt_of_nonneg _ _ _ h0 (le_trans (le_abs_self ρ) h)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c _ => e c, sum_ncnt_c, abs_of_nonneg h0]
    ring
  · have e : ∀ c : ZMod n, |ncnt n c.val x (x + ρ)| = -ncnt n c.val x (x + ρ) := by
      intro c
      rw [ncnt_of_nonpos _ _ _ h0 (le_trans (neg_le_abs ρ) h)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_neg_distrib, sum_ncnt_c,
      abs_of_nonpos h0]
    ring

theorem sum_ncnt_x (c ρ : ℤ) : ∑ x : ZMod n, ncnt n c x.val ((x.val : ℤ) + ρ) = ρ := by
  unfold ncnt
  rw [Finset.sum_sub_distrib]
  have e1 : ∀ x : ZMod n, ((x.val : ℤ) + ρ - c) / n = ((x.val : ℤ) + (ρ - c)) / n := fun x => by
    congr 1; ring
  have e2 : ∀ x : ZMod n, ((x.val : ℤ) - c) / n = ((x.val : ℤ) + -c) / n := fun x => by
    rw [sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_congr rfl fun x _ => e2 x, hermite_identity,
    hermite_identity]
  ring

theorem sum_abs_ncnt_x (c ρ : ℤ) (h : |ρ| ≤ n) :
    ∑ x : ZMod n, |ncnt n c x.val ((x.val : ℤ) + ρ)| = |ρ| := by
  rcases le_total 0 ρ with h0 | h0
  · have e : ∀ x : ZMod n,
        |ncnt n c x.val ((x.val : ℤ) + ρ)| = ncnt n c x.val ((x.val : ℤ) + ρ) := by
      intro x
      rw [ncnt_of_nonneg _ _ _ h0 (le_trans (le_abs_self ρ) h)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => e x, sum_ncnt_x, abs_of_nonneg h0]
  · have e : ∀ x : ZMod n,
        |ncnt n c x.val ((x.val : ℤ) + ρ)| = -ncnt n c x.val ((x.val : ℤ) + ρ) := by
      intro x
      rw [ncnt_of_nonpos _ _ _ h0 (le_trans (neg_le_abs ρ) h)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_neg_distrib, sum_ncnt_x,
      abs_of_nonpos h0]

theorem count_window (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    ∑ x : ZMod n, (if x.val < ℓ then (1 : ℝ) else 0) = ℓ := by
  calc ∑ x : ZMod n, (if x.val < ℓ then (1 : ℝ) else 0)
      = ∑ k ∈ range n, (if k < ℓ then (1 : ℝ) else 0) :=
        sum_zmod_val (fun k : ℕ => if k < ℓ then (1 : ℝ) else 0)
    _ = ((range ℓ).card : ℝ) := sum_range_boole_eq n (range ℓ) _ fun k => by
        simp only [Finset.mem_range]; omega
    _ = ℓ := by rw [Finset.card_range]

theorem count_sub (w : ZMod n) (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    ∑ i : ZMod n, (if (w - i).val < ℓ then (1 : ℝ) else 0) = ℓ := by
  rw [← count_window ℓ hℓ]
  exact Fintype.sum_equiv (Equiv.subLeft w) _ _ fun i => by simp

theorem emod_lt_iff_val (z : ℤ) (ℓ : ℕ) : z % n < ℓ ↔ ((z : ZMod n)).val < ℓ := by
  rw [← ZMod.val_intCast, Nat.cast_lt]

theorem count_sub_int (w : ℤ) (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    ∑ i : ZMod n, (if (w - (i.val : ℤ)) % n < ℓ then (1 : ℝ) else 0) = ℓ := by
  have e : ∀ i : ZMod n, ((w - (i.val : ℤ)) % n < ℓ) ↔ (((w : ZMod n) - i).val < ℓ) := by
    intro i
    rw [emod_lt_iff_val, Int.cast_sub, cast_val]
  simp only [e]
  exact count_sub (w : ZMod n) ℓ hℓ

theorem count_sub_two_mul {m : ℕ} (hm : n = 2 * m) (w : ℤ) (k : ℕ) (hk : k ≤ m) :
    ∑ i : ZMod n, (if (w - 2 * (i.val : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0) = 2 * k := by
  have hm0 : 0 < m := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
  have : NeZero m := ⟨by omega⟩
  have hn : (n : ℤ) = 2 * m := by exact_mod_cast hm
  have hc1 : ∑ i : ZMod n, (if (w - 2 * (i.val : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0)
      = 2 * ∑ j ∈ range m, (if (w - 2 * (j : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0) := by
    rw [sum_zmod_val (fun j : ℕ => if (w - 2 * (j : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0)]
    have hsplit : range n = range (m + m) := by rw [show n = m + m by omega]
    rw [hsplit, Finset.sum_range_add]
    have h2 : ∑ j ∈ range m,
        (if (w - 2 * ((m + j : ℕ) : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0)
        = ∑ j ∈ range m, (if (w - 2 * (j : ℤ)) % n < (2 * k : ℕ) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show w - 2 * ((m + j : ℕ) : ℤ) = (w - 2 * (j : ℤ)) + (n : ℤ) * (-1) by
        push_cast; rw [hn]; ring, Int.add_mul_emod_self_left]
    rw [h2]
    ring
  obtain ⟨q, e, hw, he0, he1, -, -⟩ := exists_ediv_emod (show (0 : ℤ) < 2 by norm_num) w
  have hc2 : ∀ j : ℕ, (w - 2 * (j : ℤ)) % n < (2 * k : ℕ) ↔ (q - (j : ℤ)) % m < k := by
    intro j
    obtain ⟨s, t, hqj, ht0, ht1, -, htm⟩ :=
      exists_ediv_emod (show (0 : ℤ) < m by exact_mod_cast hm0) (q - (j : ℤ))
    rw [htm, (ediv_emod_of npos (z := w - 2 * (j : ℤ)) (q := s) (r := e + 2 * t) (by
      rw [hn]; linarith) (by omega) (by omega)).2]
    push_cast
    omega
  rw [hc1]
  simp only [hc2]
  rw [← sum_zmod_val (n := m) (fun j : ℕ => if (q - (j : ℤ)) % m < k then (1 : ℝ) else 0),
    count_sub_int (n := m) q k hk]

theorem abs_ncnt_le_window (c x ρ lo : ℤ) (ℓ : ℕ) (hℓ : ℓ ≤ n) (hlo : lo ≤ ρ) (hlo0 : lo ≤ 0)
    (hhi : ρ ≤ lo + ℓ) (hhi0 : 0 ≤ lo + ℓ) :
    |(ncnt n c x (x + ρ) : ℝ)| ≤ if (c - x - 1 - lo) % n < ℓ then 1 else 0 := by
  have hn := npos (n := n)
  have hℓ' : (ℓ : ℤ) ≤ n := by exact_mod_cast hℓ
  rcases le_total 0 ρ with h0 | h0
  · rw [ncnt_of_nonneg c x ρ h0 (by omega)]
    obtain ⟨q, r, hz, hr0, hr1, -, hmod⟩ := exists_ediv_emod hn (c - x - 1)
    rw [hmod]
    by_cases h1 : r < ρ
    · have h2 : (c - x - 1 - lo) % n < ℓ := by
        rw [(ediv_emod_of hn (z := c - x - 1 - lo) (q := q) (r := r - lo) (by linarith) (by omega)
          (by omega)).2]
        omega
      rw [ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right h1]
      split_ifs <;> norm_num
  · rw [ncnt_of_nonpos c x ρ h0 (by omega)]
    obtain ⟨q, r, hz, hr0, hr1, -, hmod⟩ := exists_ediv_emod hn (x - c)
    rw [hmod]
    by_cases h1 : r < -ρ
    · have h2 : (c - x - 1 - lo) % n < ℓ := by
        rw [(ediv_emod_of hn (z := c - x - 1 - lo) (q := -q) (r := -r - 1 - lo) (by linarith)
          (by omega) (by omega)).2]
        omega
      rw [ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right h1]
      split_ifs <;> norm_num

section

variable {a : ℕ}

theorem fZ_periodic (a : ℕ) (t k : ℤ) : fZ n a (t + n * k) = fZ n a t := fZ_add_mul a t k

theorem sum_abs_fZ_shift (P : Params n a) (δ : ℤ) (hδ : 2 * |δ| ≤ n) :
    ∑ x : ZMod n, |fZ n a ((x.val : ℤ) + δ) - fZ n a x.val| = 2 * min |δ| a := by
  have hn := npos (n := n)
  have ha := P.a_le
  have h2a : 2 * (a : ℤ) ≤ n := by exact_mod_cast P.two_a
  have hδn : |δ| ≤ n := by linarith [abs_nonneg δ]
  by_cases hδa : |δ| ≤ a
  · have e : ∀ x : ZMod n, |fZ n a ((x.val : ℤ) + δ) - fZ n a x.val|
        = |ncnt n 0 x.val ((x.val : ℤ) + δ)| + |ncnt n a x.val ((x.val : ℤ) + δ)| := by
      intro x
      rw [fZ_sub]
      have hm := ncnt_mul_eq_zero P (x.val : ℤ) ((x.val : ℤ) + δ) (by
        rw [add_sub_cancel_left]; exact hδa)
      rcases mul_eq_zero.1 hm with h | h <;> rw [h] <;> simp
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, sum_abs_ncnt_x _ _ hδn,
      sum_abs_ncnt_x _ _ hδn, min_eq_left hδa]
    ring
  · replace hδa : (a : ℤ) < |δ| := not_le.mp hδa
    have hdisj : ∀ x : ZMod n, fZ n a x.val = 1 → fZ n a ((x.val : ℤ) + δ) = 0 := by
      intro x hx
      have hxv := ZMod.val_lt x
      rw [fZ_of_lt ha (by positivity) (by exact_mod_cast hxv)] at hx
      have hxa : (x.val : ℤ) < a := by
        by_contra hc; rw [ite_eq_right hc] at hx; exact absurd hx (by norm_num)
      rw [fZ_eq ha]
      rcases le_or_gt 0 δ with hd | hd
      · rw [abs_of_nonneg hd] at hδa hδ
        rw [(ediv_emod_of hn (z := (x.val : ℤ) + δ) (q := 0) (r := (x.val : ℤ) + δ) (by ring)
          (by omega) (by omega)).2, ite_eq_right (by omega)]
      · rw [abs_of_neg hd] at hδa hδ
        rw [(ediv_emod_of hn (z := (x.val : ℤ) + δ) (q := -1) (r := (x.val : ℤ) + δ + n)
          (by ring) (by omega) (by omega)).2, ite_eq_right (by omega)]
    have e : ∀ x : ZMod n, |fZ n a ((x.val : ℤ) + δ) - fZ n a x.val|
        = fZ n a x.val + fZ n a ((x.val : ℤ) + δ) := by
      intro x
      have h0 := fZ_nonneg ha (x.val : ℤ)
      have h1 := fZ_le_one ha (x.val : ℤ)
      have h2 := fZ_nonneg ha ((x.val : ℤ) + δ)
      have h3 := fZ_le_one ha ((x.val : ℤ) + δ)
      by_cases hx : fZ n a x.val = 1
      · rw [hx, hdisj x hx]; norm_num
      · have hx0 : fZ n a x.val = 0 := by omega
        rw [hx0, sub_zero, zero_add, abs_of_nonneg h2]
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib,
      sum_periodic_add (fZ n a) (fZ_periodic a) δ]
    have hs : ∑ x : ZMod n, fZ n a x.val = a := sum_fV P
    rw [hs, min_eq_right hδa.le]
    ring

end

end B0035
