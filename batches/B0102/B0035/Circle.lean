module

public import B0035.Diagonal
import Mathlib.Algebra.Order.Star.Int

@[expose] public section

open Finset

namespace B0035
open Statements

def circDist (n : ℕ) (x y : ZMod n) : ℤ := |lift n (x - y)|

def truncDist (n a : ℕ) (x y : ZMod n) : ℤ := min (circDist n x y) a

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
theorem circDist_nonneg (x y : ZMod n) : 0 ≤ circDist n x y := abs_nonneg _

theorem circDist_le_of_cast (x y : ZMod n) (t : ℤ) (h : (t : ZMod n) = x - y) :
    circDist n x y ≤ |t| :=
  abs_lift_le_of_cast _ t h

theorem circDist_eq_of_cast (x y : ZMod n) (t : ℤ) (h : (t : ZMod n) = x - y) (ht : 2 * |t| ≤ n) :
    circDist n x y = |t| := abs_lift_eq_of_cast _ t h ht

theorem circDist_comm (x y : ZMod n) : circDist n x y = circDist n y x := by
  apply le_antisymm
  · have := circDist_le_of_cast x y (-lift n (y - x)) (by rw [Int.cast_neg, lift_cast]; ring)
    rwa [abs_neg] at this
  · have := circDist_le_of_cast y x (-lift n (x - y)) (by rw [Int.cast_neg, lift_cast]; ring)
    rwa [abs_neg] at this

theorem circDist_triangle (x y z : ZMod n) : circDist n x z ≤ circDist n x y + circDist n y z :=
  (circDist_le_of_cast x z (lift n (x - y) + lift n (y - z))
    (by rw [Int.cast_add, lift_cast, lift_cast]; ring)).trans (abs_add_le _ _)

theorem circDist_self (x : ZMod n) : circDist n x x = 0 :=
  le_antisymm (by simpa using circDist_le_of_cast x x 0 (by simp)) (circDist_nonneg x x)

omit [NeZero n] in
theorem circDist_add_left (c x y : ZMod n) : circDist n (c + x) (c + y) = circDist n x y := by
  unfold circDist; congr 2; ring

theorem circDist_neg (x y : ZMod n) : circDist n (-x) (-y) = circDist n x y := by
  rw [circDist_comm (-x) (-y)]; unfold circDist; congr 2; ring

theorem circDist_sub_left (c x y : ZMod n) : circDist n (c - x) (c - y) = circDist n x y := by
  rw [circDist_comm (c - x) (c - y)]; unfold circDist; congr 2; ring

theorem circDist_off (x0 : ZMod n) (s s' : ℤ) (h : 2 * |s - s'| ≤ n) :
    circDist n (x0 + (s : ZMod n)) (x0 + (s' : ZMod n)) = |s - s'| :=
  circDist_eq_of_cast _ _ (s - s') (by push_cast; ring) h

theorem circDist_off_zero (x0 : ZMod n) (s : ℤ) (h : 2 * |s| ≤ n) :
    circDist n (x0 + (s : ZMod n)) x0 = |s| := by
  have := circDist_off x0 s 0 (by simpa using h)
  simpa using this

theorem exists_off (x0 x : ZMod n) : ∃ s : ℤ, x = x0 + (s : ZMod n) ∧ 2 * |s| ≤ n :=
  ⟨lift n (x - x0), by rw [lift_cast]; ring, two_mul_abs_lift_le _⟩

omit [NeZero n] in
theorem circDist_eq_abs_arc (i u : ZMod n) : circDist n u i = |arc n i u| := rfl

section

variable {a : ℕ}

theorem truncDist_comm (x y : ZMod n) : truncDist n a x y = truncDist n a y x := by
  unfold truncDist; rw [circDist_comm]

theorem abs_min_sub_min (p q c : ℤ) : |min p c - min q c| ≤ |p - q| := by
  have h := abs_min_sub_min_le_max p c q c
  rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h

theorem abs_truncDist_sub_left (x y z : ZMod n) :
    |truncDist n a x z - truncDist n a y z| ≤ circDist n x y := by
  refine (abs_min_sub_min _ _ _).trans ?_
  have h1 := circDist_triangle x y z
  have h2 := circDist_triangle y x z
  rw [circDist_comm y x] at h2
  rw [abs_le]; constructor <;> linarith

theorem abs_truncDist_sub_right (x y z : ZMod n) :
    |truncDist n a z x - truncDist n a z y| ≤ circDist n x y := by
  rw [truncDist_comm z x, truncDist_comm z y]; exact abs_truncDist_sub_left x y z

end

omit [NeZero n] in
theorem cast_eps_sq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : ZMod n) * ε = 1 := by
  rcases hε with rfl | rfl <;> simp

theorem circDist_isoF (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x y : ZMod n) :
    circDist n (isoF n c0 ε x) (isoF n c0 ε y) = circDist n x y := by
  unfold isoF
  rw [circDist_add_left]
  rcases hε with rfl | rfl
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, circDist_neg]

theorem truncDist_isoF {a : ℕ} (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x y : ZMod n) :
    truncDist n a (isoF n c0 ε x) (isoF n c0 ε y) = truncDist n a x y := by
  unfold truncDist; rw [circDist_isoF c0 hε]

omit [NeZero n] in
theorem isoF_inv (c0 : ZMod n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (w : ZMod n) :
    isoF n c0 ε ((ε : ZMod n) * (w - c0)) = w := by
  unfold isoF
  rw [← mul_assoc, cast_eps_sq hε, one_mul]
  ring

end B0035
