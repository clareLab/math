module

public import B0180.Algorithm.SetupSize
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {P x y a b : ℕ}

theorem pw_mul (hx : x ≤ P ^ a) (hy : y ≤ P ^ b) : x * y ≤ P ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem pw_add (hP : 2 ≤ P) (hx : x ≤ P ^ a) (hy : y ≤ P ^ a) : x + y ≤ P ^ (a + 1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_left (P ^ a) hP
  omega

theorem pw_mono (hP : 1 ≤ P) (hx : x ≤ P ^ a) (h : a ≤ b) : x ≤ P ^ b :=
  hx.trans (Nat.pow_le_pow_right hP h)

theorem pw_one (hx : x ≤ P) : x ≤ P ^ 1 := by rw [pow_one]; exact hx

theorem one_le_pw (hP : 1 ≤ P) (a : ℕ) : 1 ≤ P ^ a := Nat.one_le_pow _ _ hP

structure Scale (d n r P Q : ℕ) : Prop where
  dim : 2 ≤ d
  size : n + 2 ≤ P
  radius : r ≤ n
  one : 1 ≤ r
  power : r ^ d ≤ n
  constant : bigM d ≤ P
  multiplier : radiusMultiplier d * r ≤ P
  big : ∀ k ≤ 1024, P ^ k ≤ Q

variable {d n r Q : ℕ}

namespace Scale

variable (h : Scale d n r P Q)
include h

theorem two : 2 ≤ P := by have := h.size; omega

theorem four : 4 ≤ P := by
  have h1 : 2 ^ 2 ≤ bigM d := Nat.pow_le_pow_right (by norm_num)
    ((show 2 ≤ 2 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by
      have := h.dim; omega)))
  have := h.constant
  norm_num at h1
  omega

theorem pos : 1 ≤ P := by have := h.size; omega

theorem n_le : n ≤ P ^ 1 := pw_one (by have := h.size; omega)

theorem r_le : r ≤ P ^ 1 := pw_one (by have := h.size; have := h.radius; omega)

theorem const {c : ℕ} (hc : c ≤ bigM d) : c ≤ P ^ 1 := pw_one (hc.trans h.constant)

theorem le_Q {k : ℕ} (hx : x ≤ P ^ k) (hk : k ≤ 1024) : x ≤ Q := hx.trans (h.big k hk)

theorem lt_Q {k : ℕ} (hx : x ≤ P ^ k) (hk : k < 1024) : x < Q :=
  lt_of_lt_of_le (lt_of_le_of_lt hx (Nat.pow_lt_pow_right h.two (Nat.lt_succ_self k)))
    (h.big (k + 1) hk)

theorem c_le {a' : ℕ} (hx : x ≤ 2 ^ a') (ha : a' ≤ 8 * (d + 4) ^ 3) : x ≤ P ^ 1 :=
  h.const (hx.trans (two_pow_le_bigM h.dim ha))

theorem d_le : d ≤ P ^ 1 := h.const ((by omega : d ≤ 2 * d).trans (two_d_le_bigM h.dim))

theorem d2_le : d + 2 ≤ P ^ 1 := h.const ((by have := h.dim; omega : d + 2 ≤ 2 * d).trans
  (two_d_le_bigM h.dim))

theorem c0_le : c0B d ≤ P ^ 1 := h.c_le (c0B_le d) (by nlinarith)

theorem c1_le : 3 * c1B d ≤ P ^ 1 := by
  have h1 := c1B_le d
  have e : (2 : ℕ) ^ (d ^ 2 + 4 * d + 4) = 4 * 2 ^ (d ^ 2 + 4 * d + 2) := by
    rw [show d ^ 2 + 4 * d + 4 = d ^ 2 + 4 * d + 2 + 2 by omega, pow_add]
    ring
  exact h.c_le (a' := d ^ 2 + 4 * d + 4) (by omega) (by nlinarith)

theorem tau_le : tau d ≤ P ^ 1 := h.c_le (tau_le_two_pow d) (by nlinarith)

theorem sg_le : sgB d ≤ P ^ 1 :=
  h.const ((constant_le d).2.2.2.trans (constBound_le_bigM h.dim))

theorem kN_le : kNorm d ≤ P ^ 1 := h.c_le (kNorm_le d) (by nlinarith)

theorem kD_le' : kD d ≤ P ^ 1 := h.c_le (kD_le d) (by nlinarith)

theorem qB_le' : qB d ≤ P ^ 1 := h.c_le (qB_le d) (by nlinarith)

theorem pow_d_le : 2 ^ d ≤ P ^ 1 := h.c_le (le_refl _) (by
  have : d + 4 ≤ (d + 4) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega)

theorem nNb_le' : nNb d ≤ P ^ 1 := h.const (nNb_le_bigM h.dim)

theorem M_le : bigM d ≤ P ^ 1 := pw_one h.constant

theorem B_le : radiusMultiplier d * r ≤ P ^ 1 := pw_one h.multiplier

theorem positive_le : positiveCount d r ≤ P ^ 2 := by
  have h1 := positiveCount_le h.dim h.one
  have h2 : bigM d * r ^ d ≤ P * P :=
    Nat.mul_le_mul h.constant (h.power.trans (by have := h.size; omega))
  exact (h1.trans h2).trans (le_of_eq (sq P).symm)

theorem box_le : boxCount d r ≤ P ^ 2 := by
  have h1 := boxCount_le h.dim h.one
  have h2 : bigM d * r ^ d ≤ P * P :=
    Nat.mul_le_mul h.constant (h.power.trans (by have := h.size; omega))
  exact (h1.trans h2).trans (le_of_eq (sq P).symm)

theorem upper_le {t : ℕ} (ht : t ≤ d) : upperCap d r t ≤ P ^ 4 :=
  (upperCap_le h.dim h.one h.power ht).trans (pw_mul (Nat.pow_le_pow_left h.constant 3) h.n_le)

theorem start_le : startRows d r ≤ P ^ 6 := by
  refine (startRows_le h.dim h.one h.power).trans ?_
  have h1 : 2 * bigM d ^ 4 ≤ P ^ 5 :=
    pw_mul (pw_one h.two) (Nat.pow_le_pow_left h.constant 4) |>.trans (le_of_eq (by ring))
  exact pw_mul h1 h.n_le

theorem down_le {t : ℕ} (ht : t ≤ d) : downCap d r t ≤ P ^ 7 := by
  refine (downCap_le h.dim h.one h.power ht).trans ?_
  have h1 : 3 * bigM d ^ 5 ≤ P ^ 6 :=
    pw_mul (pw_one (by have := h.four; omega : 3 ≤ P)) (Nat.pow_le_pow_left h.constant 5)
      |>.trans (le_of_eq (by ring))
  exact pw_mul h1 (pw_one (by have := h.size; omega))

theorem twoR_le : 2 * r ≤ P ^ 2 := pw_mul (pw_one h.two) h.r_le |>.trans (le_of_eq (by ring))

theorem stage_le : stageBound d r ≤ P ^ 5 := by
  unfold stageBound
  have h1 : c0B d + tau d ≤ P ^ 2 := pw_add h.two h.c0_le h.tau_le
  have h2 := pw_mul h1 h.twoR_le
  exact pw_add h.two h2 (one_le_pw h.pos 4) |>.trans (le_of_eq (by ring))

theorem Y_le : c0B d * (radiusMultiplier d * r) ≤ P ^ 2 :=
  pw_mul h.c0_le h.B_le |>.trans (le_of_eq (by ring))

theorem H_le : 2 ^ d * (2 * r) ≤ P ^ 3 :=
  pw_mul h.pow_d_le h.twoR_le |>.trans (le_of_eq (by ring))

end Scale

end B0180.Ram
