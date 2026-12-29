module

public import B0180.Algorithm.SetupRun
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n r : ℕ}

def bigM (d : ℕ) : ℕ := 2 ^ 2 ^ (d * 6)

def constBound (d : ℕ) : ℕ := 2 ^ (4 * (d + 4) ^ 2)

def upFactor (d : ℕ) : ℕ := (2 * kNorm d + 1) * (qB d + 3) + 1

def downFactor (d : ℕ) : ℕ := (2 * kD d + 1) * (qB d + 3)

def upperCap (d r t : ℕ) : ℕ := 2 * d * boxCount d r * upFactor d ^ t

def startRows (d r : ℕ) : ℕ := 2 * d * positiveCount d r + nNb d * upperCap d r d

def downCap (d r : ℕ) : ℕ → ℕ := descentCap (startRows d r) (downFactor d) (qB d)

theorem cube_le_two_pow (hd : 2 ≤ d) : 8 * (d + 4) ^ 3 ≤ 2 ^ (d * 6) := by
  have h1 : d + 4 ≤ 2 ^ (d + 1) := by
    have h := Nat.lt_two_pow_self (n := d)
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    norm_num at h4
    rw [pow_succ]
    omega
  calc 8 * (d + 4) ^ 3 ≤ 8 * (2 ^ (d + 1)) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (3 * d + 6) := by ring
    _ ≤ 2 ^ (d * 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_le_bigM (hd : 2 ≤ d) {a : ℕ} (ha : a ≤ 8 * (d + 4) ^ 3) : 2 ^ a ≤ bigM d :=
  Nat.pow_le_pow_right (by norm_num) (ha.trans (cube_le_two_pow hd))

theorem constBound_pow (hd : 2 ≤ d) : constBound d ^ d ≤ bigM d := by
  unfold constBound
  rw [← pow_mul]
  exact two_pow_le_bigM hd (by nlinarith)

theorem one_le_bigM (d : ℕ) : 1 ≤ bigM d := Nat.one_le_two_pow

theorem constBound_le_bigM (hd : 2 ≤ d) : constBound d ≤ bigM d :=
  two_pow_le_bigM hd (by nlinarith)

theorem le_constBound {x a : ℕ} (hx : x ≤ 2 ^ a) (ha : a ≤ 4 * (d + 4) ^ 2) :
    x ≤ constBound d := le_two_pow_of_le hx ha

theorem five_c0B_le (d : ℕ) : 5 * c0B d ≤ constBound d := by
  have h := c0B_le d
  have e : (2 : ℕ) ^ (d ^ 2 + 3 * d + 5) = 8 * 2 ^ (d ^ 2 + 3 * d + 2) := by
    rw [show d ^ 2 + 3 * d + 5 = d ^ 2 + 3 * d + 2 + 3 by omega, pow_add]
    ring
  exact le_constBound (a := d ^ 2 + 3 * d + 5) (by omega) (by nlinarith)

theorem seven_le (d : ℕ) : 7 * c0B d + 7 * c1B d ≤ constBound d := by
  have h0 := le_two_pow_of_le (c0B_le d) (show d ^ 2 + 3 * d + 2 ≤ d ^ 2 + 4 * d + 2 by omega)
  have h1 := c1B_le d
  have e : (2 : ℕ) ^ (d ^ 2 + 4 * d + 6) = 16 * 2 ^ (d ^ 2 + 4 * d + 2) := by
    rw [show d ^ 2 + 4 * d + 6 = d ^ 2 + 4 * d + 2 + 4 by omega, pow_add]
    ring
  exact le_constBound (a := d ^ 2 + 4 * d + 6) (by omega) (by nlinarith)

theorem upFactor_le (d : ℕ) : upFactor d ≤ constBound d := by
  have hk := kNorm_le d
  have hq := qB_le d
  have h1 : 2 * kNorm d + 1 ≤ 2 ^ (2 * d ^ 2 + 5 * d + 11) := two_mul_add_one_le_two_pow hk
  have h2 : qB d + 3 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 6) := add_three_le_two_pow hq
  have h3 := le_two_pow_mul h1 h2
  refine le_constBound (a := 2 * d ^ 2 + 5 * d + 11 + (2 * d ^ 2 + 3 * d + 6) + 1) ?_
    (by nlinarith)
  unfold upFactor
  rw [pow_succ]
  have : 1 ≤ 2 ^ (2 * d ^ 2 + 5 * d + 11 + (2 * d ^ 2 + 3 * d + 6)) := Nat.one_le_two_pow
  omega

theorem downFactor_le (d : ℕ) : downFactor d + 1 ≤ constBound d := by
  have hk := kD_le d
  have hq := qB_le d
  have h1 : 2 * kD d + 1 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 6) := two_mul_add_one_le_two_pow hk
  have h2 : qB d + 3 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 6) := add_three_le_two_pow hq
  have h3 := le_two_pow_mul h1 h2
  refine le_constBound (a := 2 * d ^ 2 + 3 * d + 6 + (2 * d ^ 2 + 3 * d + 6) + 1) ?_
    (by nlinarith)
  unfold downFactor
  rw [pow_succ]
  have : 1 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 6 + (2 * d ^ 2 + 3 * d + 6)) := Nat.one_le_two_pow
  omega

theorem nNb_le_bigM (hd : 2 ≤ d) : nNb d ≤ bigM d :=
  (nNb_le d).trans (two_pow_le_bigM hd (by nlinarith))

theorem two_d_le_bigM (hd : 2 ≤ d) : 2 * d ≤ bigM d :=
  (two_mul_le_two_pow d).trans (two_pow_le_bigM hd (by
    have h : d + 4 ≤ (d + 4) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega))

theorem qB_le_bigM (hd : 2 ≤ d) : qB d ≤ bigM d :=
  (qB_le d).trans (two_pow_le_bigM hd (by nlinarith))

theorem positiveCount_le (hd : 2 ≤ d) (hr : 1 ≤ r) :
    positiveCount d r ≤ bigM d * r ^ d := by
  unfold positiveCount
  have h1 : (2 * (2 * c0B d * r) + 1) ^ d ≤ (5 * c0B d) ^ d * r ^ d := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ d
    have := one_le_c0B d
    nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (five_c0B_le d) d).trans
    (constBound_pow hd)))

theorem boxCount_le (hd : 2 ≤ d) (hr : 1 ≤ r) : boxCount d r ≤ bigM d * r ^ d := by
  unfold boxCount
  have h1 : (2 * ((3 * c0B d + 3 * c1B d) * r) + 1) ^ d ≤ (7 * c0B d + 7 * c1B d) ^ d * r ^ d := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ d
    have := one_le_c0B d
    nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (seven_le d) d).trans
    (constBound_pow hd)))

theorem upFactor_pow_le (hd : 2 ≤ d) {t : ℕ} (ht : t ≤ d) : upFactor d ^ t ≤ bigM d := by
  have h1 : 1 ≤ upFactor d := by unfold upFactor; omega
  exact (Nat.pow_le_pow_right h1 ht).trans ((Nat.pow_le_pow_left (upFactor_le d) d).trans
    (constBound_pow hd))

theorem upperCap_le (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) {t : ℕ} (ht : t ≤ d) :
    upperCap d r t ≤ bigM d ^ 3 * n := by
  unfold upperCap
  have h1 := two_d_le_bigM hd
  have h2 := (boxCount_le hd hr).trans (Nat.mul_le_mul_left (bigM d) hn)
  have h3 := upFactor_pow_le hd ht
  calc 2 * d * boxCount d r * upFactor d ^ t ≤ bigM d * (bigM d * n) * bigM d :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = bigM d ^ 3 * n := by ring

theorem upperCap_mono (r : ℕ) {t t' : ℕ} (h : t ≤ t') : upperCap d r t ≤ upperCap d r t' := by
  unfold upperCap
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold upFactor; omega) h)

theorem startRows_le (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) :
    startRows d r ≤ 2 * bigM d ^ 4 * n := by
  unfold startRows
  have h1 := two_d_le_bigM hd
  have h2 := (positiveCount_le hd hr).trans (Nat.mul_le_mul_left (bigM d) hn)
  have h3 := nNb_le_bigM hd
  have h4 := upperCap_le hd hr hn (le_refl d)
  have hM := one_le_bigM d
  calc 2 * d * positiveCount d r + nNb d * upperCap d r d ≤
        bigM d * (bigM d * n) + bigM d * (bigM d ^ 3 * n) :=
        Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
    _ ≤ 2 * bigM d ^ 4 * n := by
        have : bigM d ^ 2 ≤ bigM d ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
        have e : bigM d * (bigM d * n) + bigM d * (bigM d ^ 3 * n) =
            bigM d ^ 2 * n + bigM d ^ 4 * n := by ring
        rw [e]
        nlinarith [Nat.mul_le_mul_right n this]

theorem descentCap_le (c0 E q : ℕ) (hE : 1 ≤ E) :
    ∀ t, descentCap c0 E q t + q ≤ (c0 + q) * (E + 1) ^ t
  | 0 => by simp [descentCap]
  | t + 1 => by
    have ih := descentCap_le c0 E q hE t
    simp only [descentCap, pow_succ]
    nlinarith

theorem downCap_le (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) {t : ℕ} (ht : t ≤ d) :
    downCap d r t ≤ 3 * bigM d ^ 5 * (n + 1) := by
  have hE : 1 ≤ downFactor d := by unfold downFactor; nlinarith
  have h1 := descentCap_le (startRows d r) (downFactor d) (qB d) hE t
  have h2 : (downFactor d + 1) ^ t ≤ bigM d :=
    (Nat.pow_le_pow_right (by omega) ht).trans ((Nat.pow_le_pow_left (downFactor_le d) d).trans
      (constBound_pow hd))
  have h3 := startRows_le hd hr hn
  have h4 := qB_le_bigM hd
  have hM := one_le_bigM d
  have h5 : (startRows d r + qB d) * (downFactor d + 1) ^ t ≤
      (2 * bigM d ^ 4 * n + bigM d) * bigM d := Nat.mul_le_mul (by omega) h2
  have h6 : (2 * bigM d ^ 4 * n + bigM d) * bigM d ≤ 3 * bigM d ^ 5 * (n + 1) := by
    have e : (2 * bigM d ^ 4 * n + bigM d) * bigM d = 2 * bigM d ^ 5 * n + bigM d ^ 2 := by ring
    have : bigM d ^ 2 ≤ bigM d ^ 5 := Nat.pow_le_pow_right hM (by norm_num)
    rw [e]
    nlinarith
  unfold downCap
  omega

theorem downCap_mono (d r : ℕ) {t t' : ℕ} (h : t ≤ t') : downCap d r t ≤ downCap d r t' :=
  cap_le (fun u => by
    show downCap d r u ≤ downCap d r u * (downFactor d + 1) + qB d
    nlinarith) h

end B0180.Ram
