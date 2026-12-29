module

public import B0180.Cover.AssembleGrid
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

theorem le_two_pow_mul {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem le_two_pow_add {x y a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) : x + y ≤ 2 ^ (a + 1) := by
  rw [pow_succ]
  omega

theorem le_two_pow_pow {x a : ℕ} (hx : x ≤ 2 ^ a) (n : ℕ) : x ^ n ≤ 2 ^ (a * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx n

theorem le_two_pow_of_le {x a b : ℕ} (hx : x ≤ 2 ^ a) (h : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem two_mul_add_one_le_two_pow {x a : ℕ} (hx : x ≤ 2 ^ a) : 2 * x + 1 ≤ 2 ^ (a + 2) := by
  have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
  omega

theorem add_three_le_two_pow {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 3 ≤ 2 ^ (a + 2) := by
  have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
  omega

theorem one_add_le_two_pow {x a : ℕ} (hx : x ≤ 2 ^ a) : 1 + x ≤ 2 ^ (a + 1) :=
  le_two_pow_add Nat.one_le_two_pow hx

theorem lin_le_two_pow {x y z a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) (hz : z ≤ 2 ^ a) :
    6 * x + 6 * y + 4 * z ≤ 2 ^ (a + 4) := by
  have e : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
  omega

theorem le_two_pow_self (d : ℕ) : d ≤ 2 ^ d := Nat.lt_two_pow_self.le

theorem tau_le_two_pow : ∀ i : ℕ, tau i ≤ 2 ^ (i ^ 2 + 2 * i + 1)
  | 0 => by simp [tau]
  | i + 1 => by
    have ih := tau_le_two_pow i
    show 2 ^ (i + 1) + 2 ^ (i + 2) * tau i ≤ 2 ^ ((i + 1) ^ 2 + 2 * (i + 1) + 1)
    have h1 : 2 ^ (i + 1) ≤ 2 ^ (i + 2 + (i ^ 2 + 2 * i + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (i + 2) * tau i ≤ 2 ^ (i + 2 + (i ^ 2 + 2 * i + 1)) :=
      le_two_pow_mul le_rfl ih
    exact le_two_pow_of_le (le_two_pow_add h1 h2) (by ring_nf; omega)

theorem alphaB_le (d : ℕ) : alphaB d ≤ 2 ^ (d ^ 2 + 1) := le_of_eq (by unfold alphaB; rw [sq])

theorem c0B_le (d : ℕ) : c0B d ≤ 2 ^ (d ^ 2 + 3 * d + 2) := by
  unfold c0B
  exact le_two_pow_of_le (le_two_pow_mul le_rfl (one_add_le_two_pow (tau_le_two_pow d)))
    (by ring_nf; omega)

theorem c1B_le (d : ℕ) : c1B d ≤ 2 ^ (d ^ 2 + 4 * d + 2) := by
  unfold c1B
  exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_self d) (c0B_le d)) (by ring_nf; omega)

theorem qB_le (d : ℕ) : qB d ≤ 2 ^ (2 * d ^ 2 + 3 * d + 4) := by
  unfold qB
  have h : 1 + 2 ^ (d + 1) ≤ 2 ^ (d + 2) := one_add_le_two_pow le_rfl
  exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul (alphaB_le d) (tau_le_two_pow d)) h)
    (by ring_nf; omega)

theorem kD_le (d : ℕ) : kD d ≤ 2 ^ (2 * d ^ 2 + 3 * d + 4) := by
  unfold kD
  have h : 1 + 3 * 2 ^ d ≤ 2 ^ (d + 2) := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have e : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; ring
    omega
  exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul (alphaB_le d) (tau_le_two_pow d)) h)
    (by ring_nf; omega)

theorem kNorm_le (d : ℕ) : kNorm d ≤ 2 ^ (2 * d ^ 2 + 5 * d + 9) := by
  have hY : 3 * c0B d + 6 * c1B d + tau d ≤ 2 ^ (d ^ 2 + 4 * d + 6) := by
    have h0 := le_two_pow_of_le (c0B_le d) (show d ^ 2 + 3 * d + 2 ≤ d ^ 2 + 4 * d + 2 by omega)
    have h1 := c1B_le d
    have h2 := le_two_pow_of_le (tau_le_two_pow d)
      (show d ^ 2 + 2 * d + 1 ≤ d ^ 2 + 4 * d + 2 by omega)
    have e : 2 ^ (d ^ 2 + 4 * d + 6) = 16 * 2 ^ (d ^ 2 + 4 * d + 2) := by
      rw [show d ^ 2 + 4 * d + 6 = d ^ 2 + 4 * d + 2 + 4 by omega, pow_add]
      ring
    omega
  have hin : tau d + 2 ^ d * (3 * c0B d + 6 * c1B d + tau d) + 2 ^ d * tau d ≤
      2 ^ (d ^ 2 + 5 * d + 8) := by
    have h1 := le_two_pow_of_le (tau_le_two_pow d)
      (show d ^ 2 + 2 * d + 1 ≤ d ^ 2 + 5 * d + 6 by omega)
    have h2 := le_two_pow_of_le (le_two_pow_mul (le_refl (2 ^ d)) hY)
      (show d + (d ^ 2 + 4 * d + 6) ≤ d ^ 2 + 5 * d + 6 by omega)
    have h3 := le_two_pow_of_le (le_two_pow_mul (le_refl (2 ^ d)) (tau_le_two_pow d))
      (show d + (d ^ 2 + 2 * d + 1) ≤ d ^ 2 + 5 * d + 6 by omega)
    have e : 2 ^ (d ^ 2 + 5 * d + 8) = 4 * 2 ^ (d ^ 2 + 5 * d + 6) := by
      rw [show d ^ 2 + 5 * d + 8 = d ^ 2 + 5 * d + 6 + 2 by omega, pow_add]
      ring
    omega
  unfold kNorm kX
  exact le_two_pow_of_le (le_two_pow_mul (alphaB_le d) hin) (by ring_nf; omega)

theorem nNb_le (d : ℕ) : nNb d ≤ 2 ^ (d ^ 3 + 5 * d ^ 2 + 5 * d + 1) := by
  have h1 : 6 * d * c1B d + 1 ≤ 2 ^ (d ^ 2 + 5 * d + 5) := by
    have h := le_two_pow_mul (le_two_pow_self d) (c1B_le d)
    have e : 2 ^ (d ^ 2 + 5 * d + 5) = 8 * 2 ^ (d + (d ^ 2 + 4 * d + 2)) := by
      rw [show d ^ 2 + 5 * d + 5 = d + (d ^ 2 + 4 * d + 2) + 3 by omega, pow_add]
      ring
    have : 1 ≤ 2 ^ (d + (d ^ 2 + 4 * d + 2)) := Nat.one_le_two_pow
    rw [mul_assoc]
    omega
  unfold nNb
  have h2 : (2 : ℕ) ≤ 2 ^ 1 := le_rfl
  exact le_two_pow_of_le (le_two_pow_mul h2 (le_two_pow_pow h1 d)) (by ring_nf; omega)

theorem two_mul_le_two_pow (d : ℕ) : 2 * d ≤ 2 ^ (d + 1) := by
  rw [pow_succ]
  have := le_two_pow_self d
  omega

theorem nTotNorm_le (d : ℕ) : nTotNorm d ≤ 2 ^ (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 3) := by
  have hA : (2 * kNorm d + 1) * (qB d + 3) ≤ 2 ^ (4 * d ^ 2 + 8 * d + 17) :=
    le_two_pow_of_le (le_two_pow_mul (two_mul_add_one_le_two_pow (kNorm_le d))
      (add_three_le_two_pow (qB_le d))) (by ring_nf; omega)
  have h9 : 6 * c0B d + 6 * c1B d + 1 ≤ 2 ^ (d ^ 2 + 4 * d + 6) := by
    have h0 := le_two_pow_of_le (c0B_le d) (show d ^ 2 + 3 * d + 2 ≤ d ^ 2 + 4 * d + 2 by omega)
    have h1 := c1B_le d
    have : 1 ≤ 2 ^ (d ^ 2 + 4 * d + 2) := Nat.one_le_two_pow
    have e : 2 ^ (d ^ 2 + 4 * d + 6) = 16 * 2 ^ (d ^ 2 + 4 * d + 2) := by
      rw [show d ^ 2 + 4 * d + 6 = d ^ 2 + 4 * d + 2 + 4 by omega, pow_add]
      ring
    omega
  have h4 : 4 * c0B d + 1 ≤ 2 ^ (d ^ 2 + 3 * d + 5) := by
    have h0 := c0B_le d
    have : 1 ≤ 2 ^ (d ^ 2 + 3 * d + 2) := Nat.one_le_two_pow
    have e : 2 ^ (d ^ 2 + 3 * d + 5) = 8 * 2 ^ (d ^ 2 + 3 * d + 2) := by
      rw [show d ^ 2 + 3 * d + 5 = d ^ 2 + 3 * d + 2 + 3 by omega, pow_add]
      ring
    omega
  have hT1 : 2 * d * (4 * c0B d + 1) ^ d ≤ 2 ^ (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 2) :=
    le_two_pow_of_le (le_two_pow_mul (two_mul_le_two_pow d) (le_two_pow_pow h4 d))
      (by ring_nf; omega)
  have hT2 : nNb d * (2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d *
      ((2 * kNorm d + 1) * (qB d + 3)) ^ d) ≤ 2 ^ (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 2) :=
    le_two_pow_of_le (le_two_pow_mul (nNb_le d) (le_two_pow_mul (le_two_pow_mul
      (two_mul_le_two_pow d) (le_two_pow_pow h9 d)) (le_two_pow_pow hA d))) (by ring_nf; omega)
  unfold nTotNorm
  exact le_two_pow_of_le (le_two_pow_add hT1 hT2) (by omega)

theorem nD_le_two_pow {d N n : ℕ} (hN : N ≤ 2 ^ n) :
    nD d N ≤ 2 ^ (n + (4 * d ^ 2 + 6 * d + 13)) := by
  have h1 : N * (2 * kD d + 1) * (qB d + 3) ≤ 2 ^ (n + (4 * d ^ 2 + 6 * d + 12)) :=
    le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul hN (two_mul_add_one_le_two_pow (kD_le d)))
      (add_three_le_two_pow (qB_le d))) (by ring_nf; omega)
  have h2 : qB d ≤ 2 ^ (n + (4 * d ^ 2 + 6 * d + 12)) :=
    le_two_pow_of_le (qB_le d) (by ring_nf; omega)
  unfold nD
  exact le_two_pow_of_le (le_two_pow_add h1 h2) (by omega)

theorem muB_le (d : ℕ) : muB d ≤ 2 ^ (d ^ 3 + 3 * d ^ 2 + 2 * d) := by
  have h : 2 * tau d ≤ 2 ^ (d ^ 2 + 2 * d + 2) := by
    rw [show d ^ 2 + 2 * d + 2 = d ^ 2 + 2 * d + 1 + 1 by omega, pow_succ]
    have := tau_le_two_pow d
    omega
  unfold muB
  have e : (2 : ℕ) ^ (d * d) ≤ 2 ^ (d ^ 2) := le_of_eq (by rw [sq])
  exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_pow h d) e) (by ring_nf; omega)

theorem bracket_le (d : ℕ) : 2 * tau d + c2B d * (kB d + 1) ≤ 2 ^ (3 * d ^ 2 + 7 * d + 10) := by
  have hc2 : c2B d ≤ 2 ^ (d ^ 2 + 4 * d + 4) := by
    unfold c2B
    have h1 : 2 ^ d + 1 ≤ 2 ^ (d + 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul (le_refl (2 ^ d))
      (two_mul_add_one_le_two_pow (tau_le_two_pow d))) h1) (by ring_nf; omega)
  have hkB : kB d + 1 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 5) := by
    have h : kB d ≤ 2 ^ (2 * d ^ 2 + 3 * d + 4) := by
      unfold kB
      exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul (alphaB_le d) (le_refl (2 ^ d)))
        (two_mul_add_one_le_two_pow (tau_le_two_pow d))) (by ring_nf; omega)
    have : 1 ≤ 2 ^ (2 * d ^ 2 + 3 * d + 4) := Nat.one_le_two_pow
    rw [show 2 * d ^ 2 + 3 * d + 5 = 2 * d ^ 2 + 3 * d + 4 + 1 by omega, pow_succ]
    omega
  have h1 : 2 * tau d ≤ 2 ^ (3 * d ^ 2 + 7 * d + 9) := by
    have := le_two_pow_of_le (tau_le_two_pow d)
      (show d ^ 2 + 2 * d + 1 ≤ 3 * d ^ 2 + 7 * d + 8 by omega)
    rw [show 3 * d ^ 2 + 7 * d + 9 = 3 * d ^ 2 + 7 * d + 8 + 1 by omega, pow_succ]
    omega
  have h2 : c2B d * (kB d + 1) ≤ 2 ^ (3 * d ^ 2 + 7 * d + 9) :=
    le_two_pow_of_le (le_two_pow_mul hc2 hkB) (by ring_nf; omega)
  exact le_two_pow_of_le (le_two_pow_add h1 h2) (by omega)

theorem one_add_Bs_le (d : ℕ) : ∀ i : ℕ,
    1 + Bs d i ≤ 2 ^ ((d ^ 3 + 6 * d ^ 2 + 9 * d + 11) * i)
  | 0 => by simp [Bs]
  | i + 1 => by
    have ih := one_add_Bs_le d i
    have hM : 1 + muB d * (2 * tau d + c2B d * (kB d + 1)) ≤
        2 ^ (d ^ 3 + 6 * d ^ 2 + 9 * d + 11) :=
      le_two_pow_of_le (one_add_le_two_pow (le_two_pow_mul (muB_le d) (bracket_le d)))
        (by ring_nf; omega)
    have hstep : 1 + Bs d (i + 1) ≤
        (1 + muB d * (2 * tau d + c2B d * (kB d + 1))) * (1 + Bs d i) := by
      show 1 + muB d * (2 * tau d * Bs d i + c2B d * (kB d + 1) * (1 + Bs d i)) ≤ _
      have h1 : 2 * tau d * Bs d i + c2B d * (kB d + 1) * (1 + Bs d i) ≤
          (2 * tau d + c2B d * (kB d + 1)) * (1 + Bs d i) := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _
      calc 1 + muB d * (2 * tau d * Bs d i + c2B d * (kB d + 1) * (1 + Bs d i))
          ≤ 1 + muB d * ((2 * tau d + c2B d * (kB d + 1)) * (1 + Bs d i)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
        _ ≤ (1 + Bs d i) + muB d * ((2 * tau d + c2B d * (kB d + 1)) * (1 + Bs d i)) :=
            Nat.add_le_add_right (Nat.le_add_right _ _) _
        _ = (1 + muB d * (2 * tau d + c2B d * (kB d + 1))) * (1 + Bs d i) := by ring
    calc 1 + Bs d (i + 1) ≤ (1 + muB d * (2 * tau d + c2B d * (kB d + 1))) * (1 + Bs d i) :=
          hstep
      _ ≤ 2 ^ (d ^ 3 + 6 * d ^ 2 + 9 * d + 11) *
          2 ^ ((d ^ 3 + 6 * d ^ 2 + 9 * d + 11) * i) := Nat.mul_le_mul hM ih
      _ = 2 ^ ((d ^ 3 + 6 * d ^ 2 + 9 * d + 11) * (i + 1)) := by rw [← pow_add]; congr 1; ring

theorem lam_pow_le {lam f d : ℕ} (hl : lam ≤ 2 ^ (d ^ 2 + 3 * d + 4)) (hf : f ≤ d) :
    lam ^ (f - 1) ≤ 2 ^ ((d ^ 2 + 3 * d + 4) * d) :=
  le_two_pow_of_le (le_two_pow_pow hl _) (Nat.mul_le_mul_left _ (by omega))

theorem first_term_le {d f lam : ℕ} (hf : f ≤ d) (hl : lam ≤ 2 ^ (d ^ 2 + 3 * d + 4)) :
    f * (2 * d * (1 + Bs d d) * lam ^ (f - 1)) ≤
      2 ^ (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) := by
  have hf' : f ≤ 2 ^ d := hf.trans (le_two_pow_self d)
  exact le_two_pow_of_le (le_two_pow_mul hf' (le_two_pow_mul (le_two_pow_mul
    (two_mul_le_two_pow d) (one_add_Bs_le d d)) (lam_pow_le hl hf))) (by ring_nf; omega)

theorem second_term_le {d f lam : ℕ} (hd : 1 ≤ d) (hf : f ≤ d)
    (hl : lam ≤ 2 ^ (d ^ 2 + 3 * d + 4)) :
    f * ((2 * sgB d + 1) * (lam + 1) ^ (f - 1) * muB d) ≤
      2 ^ (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) := by
  have hf' : f ≤ 2 ^ d := hf.trans (le_two_pow_self d)
  have hsg : sgB d ≤ 2 ^ (d ^ 2 + 3 * d + 3) := by
    unfold sgB
    have h := le_two_pow_mul (le_refl (2 ^ d)) (tau_le_two_pow d)
    have e : 2 ^ (d ^ 2 + 3 * d + 3) = 4 * 2 ^ (d + (d ^ 2 + 2 * d + 1)) := by
      rw [show d ^ 2 + 3 * d + 3 = d + (d ^ 2 + 2 * d + 1) + 2 by omega, pow_add]
      ring
    rw [mul_assoc]
    omega
  have hl1 : lam + 1 ≤ 2 ^ (d ^ 2 + 3 * d + 5) := by
    have : 1 ≤ 2 ^ (d ^ 2 + 3 * d + 4) := Nat.one_le_two_pow
    rw [show d ^ 2 + 3 * d + 5 = d ^ 2 + 3 * d + 4 + 1 by omega, pow_succ]
    omega
  have hp : (lam + 1) ^ (f - 1) ≤ 2 ^ ((d ^ 2 + 3 * d + 5) * d) :=
    le_two_pow_of_le (le_two_pow_pow hl1 _) (Nat.mul_le_mul_left _ (by omega))
  refine le_two_pow_of_le (le_two_pow_mul hf' (le_two_pow_mul (le_two_pow_mul
    (two_mul_add_one_le_two_pow hsg) hp) (muB_le d))) ?_
  ring_nf
  omega

def sumSub (d i : ℕ) : ℕ := ∑ j ∈ range (i + 1), (d - j)

theorem sumSub_succ (d i : ℕ) : sumSub d (i + 1) = sumSub d i + (d - (i + 1)) := by
  unfold sumSub
  rw [sum_range_succ]

theorem cclGrid_le (d : ℕ) (hd : 1 ≤ d) : ∀ (i N n lam : ℕ), N ≤ 2 ^ n →
    lam ≤ 2 ^ (d ^ 2 + 3 * d + 4) →
    cclGrid d i N lam ≤ 2 ^ (sumSub d i * (n + i * (4 * d ^ 2 + 6 * d + 13) + 2) +
      (i + 1) * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2)) := by
  intro i
  induction i with
  | zero =>
    intro N n lam hN hl
    have hN' : 2 * N + 1 ≤ 2 ^ (n + 2) := two_mul_add_one_le_two_pow hN
    have hb := first_term_le (le_refl d) hl
    show (2 * N + 1) ^ d * d * (2 * d * (1 + Bs d d) * lam ^ (d - 1)) ≤ _
    calc (2 * N + 1) ^ d * d * (2 * d * (1 + Bs d d) * lam ^ (d - 1))
        = (2 * N + 1) ^ d * (d * (2 * d * (1 + Bs d d) * lam ^ (d - 1))) := by ring
      _ ≤ _ := by
        refine le_two_pow_of_le (le_two_pow_mul (le_two_pow_pow hN' d) hb) ?_
        simp only [sumSub, zero_add, sum_range_one, Nat.sub_zero, zero_mul, add_zero, one_mul]
        ring_nf
        omega
  | succ i ih =>
    intro N n lam hN hl
    have hfd : d - (i + 1) ≤ d := Nat.sub_le _ _
    have hN' : 2 * N + 1 ≤ 2 ^ (n + 2) := two_mul_add_one_le_two_pow hN
    have hτ : 2 * tau d ≤ 2 ^ (d ^ 2 + 3 * d + 4) := by
      have := le_two_pow_of_le (tau_le_two_pow d)
        (show d ^ 2 + 2 * d + 1 ≤ d ^ 2 + 3 * d + 3 by omega)
      rw [show d ^ 2 + 3 * d + 4 = d ^ 2 + 3 * d + 3 + 1 by omega, pow_succ]
      omega
    have hc := ih (nD d N) (n + (4 * d ^ 2 + 6 * d + 13)) (2 * tau d) (nD_le_two_pow hN) hτ
    have h1 := first_term_le (lam := lam) hfd hl
    have h2 := second_term_le (lam := lam) hd hfd hl
    have hc1 := one_add_le_two_pow hc
    have hbr : (d - (i + 1)) * (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
        (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
          cclGrid d i (nD d N) (2 * tau d)) ≤
        2 ^ ((d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) +
          (sumSub d i * (n + (4 * d ^ 2 + 6 * d + 13) + i * (4 * d ^ 2 + 6 * d + 13) + 2) +
            (i + 1) * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) + 1)) := by
      rw [pow_add]
      calc (d - (i + 1)) * (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
            (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
              cclGrid d i (nD d N) (2 * tau d))
          = (d - (i + 1)) * (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1)) +
            (d - (i + 1)) * ((2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d) *
              cclGrid d i (nD d N) (2 * tau d) := by ring
        _ ≤ 2 ^ (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) +
            2 ^ (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) *
              cclGrid d i (nD d N) (2 * tau d) := Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)
        _ = 2 ^ (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 1) *
            (1 + cclGrid d i (nD d N) (2 * tau d)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hc1
    show (2 * N + 1) ^ (d - (i + 1)) * (d - (i + 1)) *
        (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
          (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
            cclGrid d i (nD d N) (2 * tau d)) ≤ _
    calc (2 * N + 1) ^ (d - (i + 1)) * (d - (i + 1)) *
          (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
            (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
              cclGrid d i (nD d N) (2 * tau d))
        = (2 * N + 1) ^ (d - (i + 1)) * ((d - (i + 1)) *
          (2 * d * (1 + Bs d d) * lam ^ (d - (i + 1) - 1) +
            (2 * sgB d + 1) * (lam + 1) ^ (d - (i + 1) - 1) * muB d *
              cclGrid d i (nD d N) (2 * tau d))) := by ring
      _ ≤ _ := by
        refine le_two_pow_of_le (le_two_pow_mul (le_two_pow_pow hN' (d - (i + 1))) hbr) ?_
        rw [sumSub_succ]
        generalize d - (i + 1) = f
        generalize sumSub d i = s
        have hz : 0 ≤ f * ((i + 1) * (4 * d ^ 2 + 6 * d + 13)) := Nat.zero_le _
        ring_nf
        omega

theorem two_mul_sumSub (d : ℕ) (hd : 1 ≤ d) : 2 * sumSub d (d - 1) = d * (d + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [show e + 1 - 1 = e by omega]
  unfold sumSub
  clear hd
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    have h : ∑ j ∈ range (e + 1), (e + 1 + 1 - j) =
        ∑ j ∈ range (e + 1), (e + 1 - j) + (e + 1) := by
      rw [sum_congr rfl fun j hj => show e + 1 + 1 - j = (e + 1 - j) + 1 by
        have := mem_range.1 hj
        omega, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    have e2 : e + 1 + 1 - (e + 1) = 1 := by omega
    rw [h, e2]
    linarith

theorem sumSub_mono {d i i' : ℕ} (h : i ≤ i') : sumSub d i ≤ sumSub d i' :=
  sum_le_sum_of_subset (range_subset_range.2 (by omega))

theorem cBarGrid_le (d : ℕ) (hd : 1 ≤ d) :
    cBarGrid d ≤ 2 ^ (sumSub d (d - 1) * (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 3 +
      (d - 1) * (4 * d ^ 2 + 6 * d + 13) + 2) +
        d * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) + d) := by
  set E := sumSub d (d - 1) * (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 3 +
      (d - 1) * (4 * d ^ 2 + 6 * d + 13) + 2) + d * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2)
    with hE
  have hl : 2 * c0B d + 1 ≤ 2 ^ (d ^ 2 + 3 * d + 4) := two_mul_add_one_le_two_pow (c0B_le d)
  have hterm : ∀ i ∈ range (d + 1), cclGrid d i (nTotNorm d) (2 * c0B d + 1) ≤ 2 ^ E := by
    intro i hi
    have hi' := mem_range.1 hi
    by_cases hid : i = d
    · rw [hid, cclGrid_self d _ _ hd]
      exact Nat.zero_le _
    · have h := cclGrid_le d hd i (nTotNorm d) _ _ (nTotNorm_le d) hl
      refine le_two_pow_of_le h ?_
      have h1 : sumSub d i ≤ sumSub d (d - 1) := sumSub_mono (by omega)
      have h2 : i * (4 * d ^ 2 + 6 * d + 13) ≤ (d - 1) * (4 * d ^ 2 + 6 * d + 13) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (i + 1) * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) ≤
          d * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [hE]
      exact Nat.add_le_add (Nat.mul_le_mul h1 (by omega)) h3
  unfold cBarGrid
  calc ∑ i ∈ range (d + 1), cclGrid d i (nTotNorm d) (2 * c0B d + 1)
      ≤ (range (d + 1)).card • 2 ^ E := sum_le_card_nsmul _ _ _ hterm
    _ = (d + 1) * 2 ^ E := by rw [card_range, smul_eq_mul]
    _ ≤ 2 ^ d * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (E + d) := by rw [← pow_add, add_comm]

theorem vBar_le (d : ℕ) (hd : 1 ≤ d) : vBar d ≤ 2 ^ (d ^ 4 + 4 * d ^ 3 + 7 * d ^ 2 + 8 * d) := by
  have hγ : gammaB d ≤ 2 ^ (d ^ 2 + 2 * d + 3) := by
    unfold gammaB
    rw [← pow_add]
    exact le_two_pow_of_le (one_add_le_two_pow le_rfl) (by ring_nf; omega)
  have hβ : betaB d ≤ 2 ^ (d ^ 3 + 3 * d ^ 2 + 4 * d + 1) := by
    unfold betaB
    rw [← pow_add]
    exact le_two_pow_of_le (le_two_pow_mul le_rfl (le_two_pow_pow hγ d)) (by ring_nf; omega)
  have h6 : 6 * d ≤ 2 ^ (d + 3) := by
    have := le_two_pow_self d
    have e : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [pow_add]; ring
    omega
  have hs : 2 * betaB d + 6 * d ≤ 2 ^ (d ^ 3 + 3 * d ^ 2 + 4 * d + 3) := by
    have h1 : 2 * betaB d ≤ 2 ^ (d ^ 3 + 3 * d ^ 2 + 4 * d + 2) := by
      rw [show d ^ 3 + 3 * d ^ 2 + 4 * d + 2 = d ^ 3 + 3 * d ^ 2 + 4 * d + 1 + 1 by omega,
        pow_succ]
      omega
    have h2 : 6 * d ≤ 2 ^ (d ^ 3 + 3 * d ^ 2 + 4 * d + 2) := le_two_pow_of_le h6 (by
      have : 0 ≤ d ^ 3 := Nat.zero_le _
      have : 0 ≤ d ^ 2 := Nat.zero_le _
      omega)
    exact le_two_pow_of_le (le_two_pow_add h1 h2) (by omega)
  have ht : 2 * tau d ≤ 2 ^ (d ^ 2 + 2 * d + 2) := by
    rw [show d ^ 2 + 2 * d + 2 = d ^ 2 + 2 * d + 1 + 1 by omega, pow_succ]
    have := tau_le_two_pow d
    omega
  unfold vBar
  exact le_two_pow_of_le (le_two_pow_mul (le_two_pow_mul (le_two_pow_pow ht d)
    (le_two_pow_pow h6 d)) (le_two_pow_pow hs d)) (by ring_nf; omega)

theorem aB_le (d : ℕ) : aB d ≤ 2 ^ (d ^ 2 + 6 * d + 11) := by
  have hk : kRho d ≤ 2 ^ (d ^ 2 + 4 * d + 6) := by
    unfold kRho
    refine le_two_pow_of_le (lin_le_two_pow (a := d ^ 2 + 4 * d + 2)
      (le_two_pow_of_le (c0B_le d) (by omega)) (c1B_le d)
      (le_two_pow_of_le (le_two_pow_self d) (by
        have : 0 ≤ d ^ 2 := Nat.zero_le _
        omega))) (by omega)
  have hc : 4 * d * (2 * d + 1) ≤ 2 ^ (2 * d + 4) := by
    have h1 := le_two_pow_self d
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h3 : 2 * d + 1 ≤ 3 * 2 ^ d := by omega
    have e : 2 ^ (2 * d + 4) = 16 * (2 ^ d * 2 ^ d) := by
      rw [show 2 * d + 4 = d + d + 4 by omega, pow_add, pow_add]
      ring
    calc 4 * d * (2 * d + 1) = 4 * (d * (2 * d + 1)) := by ring
      _ ≤ 4 * (2 ^ d * (3 * 2 ^ d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h3)
      _ = 12 * (2 ^ d * 2 ^ d) := by ring
      _ ≤ 16 * (2 ^ d * 2 ^ d) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (2 * d + 4) := e.symm
  have hr : orbitRadius d (kRho d) ≤ 2 ^ (d ^ 2 + 6 * d + 10) := by
    unfold orbitRadius
    exact le_two_pow_of_le (le_two_pow_mul hc hk) (by ring_nf; omega)
  have h10 : 10 * c1B d ≤ 2 ^ (d ^ 2 + 6 * d + 10) := by
    have h := c1B_le d
    have e : 2 ^ (d ^ 2 + 4 * d + 6) = 16 * 2 ^ (d ^ 2 + 4 * d + 2) := by
      rw [show d ^ 2 + 4 * d + 6 = d ^ 2 + 4 * d + 2 + 4 by omega, pow_add]
      ring
    have h' : 10 * c1B d ≤ 2 ^ (d ^ 2 + 4 * d + 6) := by omega
    exact le_two_pow_of_le h' (by omega)
  unfold aB
  exact le_two_pow_of_le (le_two_pow_add hr h10) (by omega)

theorem cCGrid_le (d : ℕ) (hd : 1 ≤ d) :
    cCGrid d ≤ 2 ^ (sumSub d (d - 1) * (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 3 +
      (d - 1) * (4 * d ^ 2 + 6 * d + 13) + 2) +
        d * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) + d +
          (d ^ 4 + 4 * d ^ 3 + 7 * d ^ 2 + 8 * d) + (d ^ 3 + 6 * d ^ 2 + 14 * d + 1) + 1) := by
  have ha := aB_le d
  have h4 : 4 * aB d + 3 ≤ 2 ^ (d ^ 2 + 6 * d + 14) := by
    have : 1 ≤ 2 ^ (d ^ 2 + 6 * d + 11) := Nat.one_le_two_pow
    have e : 2 ^ (d ^ 2 + 6 * d + 14) = 8 * 2 ^ (d ^ 2 + 6 * d + 11) := by
      rw [show d ^ 2 + 6 * d + 14 = d ^ 2 + 6 * d + 11 + 3 by omega, pow_add]
      ring
    omega
  have hA : 1 + (4 * aB d + 3) ^ d ≤ 2 ^ (d ^ 3 + 6 * d ^ 2 + 14 * d + 1) :=
    le_two_pow_of_le (one_add_le_two_pow (le_two_pow_pow h4 d)) (by ring_nf; omega)
  have hB : d * (2 * aB d + 1) ^ d ≤ 2 ^ (d ^ 3 + 6 * d ^ 2 + 14 * d + 1) :=
    le_two_pow_of_le (le_two_pow_mul (le_two_pow_self d)
      (le_two_pow_pow (two_mul_add_one_le_two_pow ha) d)) (by ring_nf; omega)
  have hP := le_two_pow_mul (le_two_pow_mul (cBarGrid_le d hd) (vBar_le d hd)) hA
  unfold cCGrid
  exact le_two_pow_add hP (le_two_pow_of_le hB (by omega))

theorem cDGrid_le (d : ℕ) (hd : 2 ≤ d) : cDGrid d ≤ 2 ^ (6 * d ^ 6 + 59 * d ^ 5) := by
  have hC := cCGrid_le d (by omega)
  set X := sumSub d (d - 1) * (6 * d ^ 3 + 17 * d ^ 2 + 29 * d + 3 +
      (d - 1) * (4 * d ^ 2 + 6 * d + 13) + 2) +
        d * (d ^ 4 + 7 * d ^ 3 + 12 * d ^ 2 + 17 * d + 2) + d +
          (d ^ 4 + 4 * d ^ 3 + 7 * d ^ 2 + 8 * d) + (d ^ 3 + 6 * d ^ 2 + 14 * d + 1) + 1 with hX
  have h2 : 2 * cCGrid d ≤ 2 ^ (X + 1) := by rw [pow_succ]; omega
  have h4 : (4 : ℕ) ≤ 2 ^ 2 := by norm_num
  have hD : cDGrid d ≤ 2 ^ (2 + (X + 1) * d) := by
    unfold cDGrid
    exact le_two_pow_mul h4 (le_two_pow_pow h2 d)
  refine le_two_pow_of_le hD ?_
  have hs := two_mul_sumSub d (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [show e + 2 - 1 = e + 1 by omega] at hX hs
  set s := sumSub (e + 2) (e + 1) with hsdef
  have key : 2 * (2 + (X + 1) * (e + 2)) ≤
      2 * (6 * (e + 2) ^ 6 + 59 * (e + 2) ^ 5) := by
    rw [hX]
    calc _ = 4 + (2 * s) * (6 * (e + 2) ^ 3 + 17 * (e + 2) ^ 2 + 29 * (e + 2) + 3 +
          (e + 1) * (4 * (e + 2) ^ 2 + 6 * (e + 2) + 13) + 2) * (e + 2) +
        2 * ((e + 2) * ((e + 2) ^ 4 + 7 * (e + 2) ^ 3 + 12 * (e + 2) ^ 2 + 17 * (e + 2) + 2) +
          (e + 2) + ((e + 2) ^ 4 + 4 * (e + 2) ^ 3 + 7 * (e + 2) ^ 2 + 8 * (e + 2)) +
          ((e + 2) ^ 3 + 6 * (e + 2) ^ 2 + 14 * (e + 2) + 1) + 1 + 1) * (e + 2) := by ring
      _ = 4 + ((e + 2) * (e + 2 + 1)) * (6 * (e + 2) ^ 3 + 17 * (e + 2) ^ 2 + 29 * (e + 2) + 3 +
          (e + 1) * (4 * (e + 2) ^ 2 + 6 * (e + 2) + 13) + 2) * (e + 2) +
        2 * ((e + 2) * ((e + 2) ^ 4 + 7 * (e + 2) ^ 3 + 12 * (e + 2) ^ 2 + 17 * (e + 2) + 2) +
          (e + 2) + ((e + 2) ^ 4 + 4 * (e + 2) ^ 3 + 7 * (e + 2) ^ 2 + 8 * (e + 2)) +
          ((e + 2) ^ 3 + 6 * (e + 2) ^ 2 + 14 * (e + 2) + 1) + 1 + 1) * (e + 2) := by rw [hs]
      _ ≤ 4 + ((e + 2) * (e + 2 + 1)) * (6 * (e + 2) ^ 3 + 17 * (e + 2) ^ 2 + 29 * (e + 2) + 3 +
          (e + 1) * (4 * (e + 2) ^ 2 + 6 * (e + 2) + 13) + 2) * (e + 2) +
        2 * ((e + 2) * ((e + 2) ^ 4 + 7 * (e + 2) ^ 3 + 12 * (e + 2) ^ 2 + 17 * (e + 2) + 2) +
          (e + 2) + ((e + 2) ^ 4 + 4 * (e + 2) ^ 3 + 7 * (e + 2) ^ 2 + 8 * (e + 2)) +
          ((e + 2) ^ 3 + 6 * (e + 2) ^ 2 + 14 * (e + 2) + 1) + 1 + 1) * (e + 2) +
        (24 + 1762 * e + 3134 * e ^ 2 + 2120 * e ^ 3 + 641 * e ^ 4 + 73 * e ^ 5) :=
          Nat.le_add_right _ _
      _ = 2 * (6 * (e + 2) ^ 6 + 59 * (e + 2) ^ 5) := by ring
  exact Nat.le_of_mul_le_mul_left key (by norm_num)

end B0180
