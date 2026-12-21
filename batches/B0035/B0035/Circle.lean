module

public import B0035.Diagonal
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

def dd (n : ℕ) (x y : ZMod n) : ℤ := |lift n (x - y)|

def mm (n a : ℕ) (x y : ZMod n) : ℤ := min (dd n x y) a

def isoF (n : ℕ) (c0 : ZMod n) (ε : ℤ) (x : ZMod n) : ZMod n := c0 + (ε : ZMod n) * x

variable {n : ℕ} [NeZero n]

theorem lift_eq_of_cast (t : ℤ) (h1 : -(n : ℤ) < 2 * t) (h2 : 2 * t ≤ n) :
    lift n (t : ZMod n) = t := by
  have hn := npos (n := n)
  have hv : (((t : ZMod n).val : ℕ) : ℤ) = t % n := ZMod.val_intCast t
  unfold lift
  rcases le_or_gt 0 t with ht | ht
  · have e : t % n = t := Int.emod_eq_of_lt ht (by omega)
    have hc : 2 * (t : ZMod n).val ≤ n := by
      have : ((2 * (t : ZMod n).val : ℕ) : ℤ) ≤ n := by push_cast; rw [hv, e]; exact h2
      exact_mod_cast this
    rw [ite_eq_left hc, hv, e]
  · have e : t % n = t + n :=
      (ediv_emod_of hn (z := t) (q := -1) (r := t + n) (by ring) (by omega) (by omega)).2
    have hc : ¬ 2 * (t : ZMod n).val ≤ n := by
      intro hc
      have : ((2 * (t : ZMod n).val : ℕ) : ℤ) ≤ n := by exact_mod_cast hc
      push_cast at this
      rw [hv, e] at this
      omega
    rw [ite_eq_right hc, hv, e]
    ring

theorem abs_lift_le_of_cast (x : ZMod n) (t : ℤ) (h : (t : ZMod n) = x) : |lift n x| ≤ |t| := by
  have hr := lift_range (n := n) x
  have hn := npos (n := n)
  have hd : (n : ℤ) ∣ t - lift n x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, lift_cast, sub_self]
  obtain ⟨k, hk⟩ := hd
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hk1 : k ≤ -1 := by omega
    have : t ≤ lift n x - n := by nlinarith
    rcases abs_cases (lift n x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases t with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega
  · obtain rfl : t = lift n x := by subst hk0; omega
    exact le_refl _
  · have hk1 : 1 ≤ k := by omega
    have : lift n x + n ≤ t := by nlinarith
    rcases abs_cases (lift n x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases t with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega

theorem abs_lift_eq_of_cast (x : ZMod n) (t : ℤ) (h : (t : ZMod n) = x) (ht : 2 * |t| ≤ n) :
    |lift n x| = |t| := by
  have hn := npos (n := n)
  have h1 := neg_abs_le t
  have h2 := le_abs_self t
  by_cases hb : -(n : ℤ) < 2 * t
  · rw [← h, lift_eq_of_cast t hb (by linarith)]
  · have ht0 : 2 * t = -n := by
      rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at ht <;> omega
    have hc : ((-t : ℤ) : ZMod n) = x := by
      rw [← h, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-1, by linarith⟩
    rw [← hc, lift_eq_of_cast (-t) (by omega) (by omega), abs_neg]

theorem two_mul_abs_lift_le (x : ZMod n) : 2 * |lift n x| ≤ n := by
  have := lift_range (n := n) x
  rcases abs_cases (lift n x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega

omit [NeZero n] in
theorem dd_nonneg (x y : ZMod n) : 0 ≤ dd n x y := abs_nonneg _

theorem dd_le_of_cast (x y : ZMod n) (t : ℤ) (h : (t : ZMod n) = x - y) : dd n x y ≤ |t| :=
  abs_lift_le_of_cast _ t h

theorem dd_eq_of_cast (x y : ZMod n) (t : ℤ) (h : (t : ZMod n) = x - y) (ht : 2 * |t| ≤ n) :
    dd n x y = |t| := abs_lift_eq_of_cast _ t h ht

theorem dd_comm (x y : ZMod n) : dd n x y = dd n y x := by
  apply le_antisymm
  · have := dd_le_of_cast x y (-lift n (y - x)) (by rw [Int.cast_neg, lift_cast]; ring)
    rwa [abs_neg] at this
  · have := dd_le_of_cast y x (-lift n (x - y)) (by rw [Int.cast_neg, lift_cast]; ring)
    rwa [abs_neg] at this

theorem dd_triangle (x y z : ZMod n) : dd n x z ≤ dd n x y + dd n y z :=
  (dd_le_of_cast x z (lift n (x - y) + lift n (y - z))
    (by rw [Int.cast_add, lift_cast, lift_cast]; ring)).trans (abs_add_le _ _)

theorem dd_self (x : ZMod n) : dd n x x = 0 :=
  le_antisymm (by simpa using dd_le_of_cast x x 0 (by simp)) (dd_nonneg x x)

omit [NeZero n] in
theorem dd_add_left (c x y : ZMod n) : dd n (c + x) (c + y) = dd n x y := by
  unfold dd; congr 2; ring

theorem dd_neg (x y : ZMod n) : dd n (-x) (-y) = dd n x y := by
  rw [dd_comm (-x) (-y)]; unfold dd; congr 2; ring

theorem dd_sub_left (c x y : ZMod n) : dd n (c - x) (c - y) = dd n x y := by
  rw [dd_comm (c - x) (c - y)]; unfold dd; congr 2; ring

theorem dd_off (x0 : ZMod n) (s s' : ℤ) (h : 2 * |s - s'| ≤ n) :
    dd n (x0 + (s : ZMod n)) (x0 + (s' : ZMod n)) = |s - s'| :=
  dd_eq_of_cast _ _ (s - s') (by push_cast; ring) h

theorem dd_off_zero (x0 : ZMod n) (s : ℤ) (h : 2 * |s| ≤ n) :
    dd n (x0 + (s : ZMod n)) x0 = |s| := by
  have := dd_off x0 s 0 (by simpa using h)
  simpa using this

theorem exists_off (x0 x : ZMod n) : ∃ s : ℤ, x = x0 + (s : ZMod n) ∧ 2 * |s| ≤ n :=
  ⟨lift n (x - x0), by rw [lift_cast]; ring, two_mul_abs_lift_le _⟩

omit [NeZero n] in
theorem dd_eq_abs_arc (i u : ZMod n) : dd n u i = |arc n i u| := rfl

section

variable {a : ℕ}

theorem mm_comm (x y : ZMod n) : mm n a x y = mm n a y x := by unfold mm; rw [dd_comm]

theorem abs_min_sub_min (p q c : ℤ) : |min p c - min q c| ≤ |p - q| := by
  have h := abs_min_sub_min_le_max p c q c
  rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h

theorem abs_mm_sub_left (x y z : ZMod n) : |mm n a x z - mm n a y z| ≤ dd n x y := by
  refine (abs_min_sub_min _ _ _).trans ?_
  have h1 := dd_triangle x y z
  have h2 := dd_triangle y x z
  rw [dd_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

theorem abs_mm_sub_right (x y z : ZMod n) : |mm n a z x - mm n a z y| ≤ dd n x y := by
  rw [mm_comm z x, mm_comm z y]; exact abs_mm_sub_left x y z

end

omit [NeZero n] in
theorem cast_eps_sq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : ZMod n) * ε = 1 := by
  rcases hε with rfl | rfl <;> simp

theorem dd_isoF (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x y : ZMod n) :
    dd n (isoF n c0 ε x) (isoF n c0 ε y) = dd n x y := by
  unfold isoF
  rw [dd_add_left]
  rcases hε with rfl | rfl
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, dd_neg]

theorem mm_isoF {a : ℕ} (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x y : ZMod n) :
    mm n a (isoF n c0 ε x) (isoF n c0 ε y) = mm n a x y := by
  unfold mm; rw [dd_isoF c0 hε]

omit [NeZero n] in
theorem isoF_inv (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (w : ZMod n) :
    isoF n c0 ε ((ε : ZMod n) * (w - c0)) = w := by
  unfold isoF
  rw [← mul_assoc, cast_eps_sq hε, one_mul]
  ring

end B0035
