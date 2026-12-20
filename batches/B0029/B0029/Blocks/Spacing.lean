module

public import B0029.Partition
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0029.Blocks
open Finset

def width (d : ℕ) := ((d + 1) * (d + 3)) / 2
def gap (d a : ℕ) := d - a / 2
structure Spacing where
  period : ℕ
  lift : ℕ → ℕ
  positive : 0 < period
  decreasing : ∀ {a b}, a ≤ b → lift b ≤ lift a
  rising : ∀ {a b}, a ≤ b → a + lift a ≤ b + lift b
  fits : ∀ {a}, 0 < lift a → a + lift a + a * lift a ≤ period
  tie : ∀ {a b}, a < b → 0 < lift b → lift b = lift a → a * (lift a + 2) ≤ period + 1

variable {a b d i j u v : ℕ}

theorem enough (d : ℕ) : d ^ 2 + 4 * d + 2 ≤ 2 * width d := by
  unfold width
  rw [show (d + 1) * (d + 3) = d ^ 2 + 4 * d + 3 by ring]
  omega

theorem gap_fits (h : 0 < gap d a) : a + gap d a + a * gap d a ≤ width d := by
  have large := enough d
  have le : 2 * gap d a + a ≤ 2 * d + 1 := by unfold gap at *; omega
  nlinarith [Nat.mul_le_mul_left (a + 1) le, sq_nonneg ((a : ℤ) - d - 1)]

def standard (d : ℕ) : Spacing where
  period := width d
  lift := gap d
  positive := by have := enough d; omega
  decreasing := by intros; unfold gap; omega
  rising := by intros; unfold gap; omega
  fits := gap_fits
  tie := by
    intro a b lt hb eq
    have twice : 2 * gap d a + a = 2 * d := by unfold gap at *; omega
    have := enough d
    zify at twice this ⊢
    nlinarith [sq_nonneg ((a : ℤ) - d - 2), congrArg (· * (a : ℤ)) twice]

def level (G : Spacing) (a : ℕ) := a + G.lift a
def high (G : Spacing) (A : Face) := top G.period (level G A.card) A

variable {G : Spacing}

theorem level_fits (h : 0 < G.lift a) : level G a + a * G.lift a ≤ G.period := G.fits h

theorem pair_level (lt : a < b) (hb : 0 < G.lift b) :
    G.period - level G b + (G.lift b + 1) * a ≤
      2 * (G.period - level G a) + (b - a) * G.lift b := by
  have h : 0 < G.lift a := hb.trans_le (G.decreasing lt.le)
  have mono : level G a ≤ level G b := G.rising lt.le
  have fits := level_fits h
  have big := level_fits hb
  by_cases dec : G.lift b < G.lift a
  · have step := Nat.mul_le_mul_right a (show G.lift b + 1 ≤ G.lift a from dec)
    rw [Nat.mul_comm (G.lift a)] at step
    omega
  have eq : G.lift b = G.lift a := le_antisymm (G.decreasing lt.le) (le_of_not_gt dec)
  have hard := G.tie lt hb eq
  have free : G.lift b ≤ (b - a) * G.lift b := Nat.le_mul_of_pos_left _ (by omega)
  rw [eq] at free
  rw [eq, Nat.mul_comm (G.lift a + 1), Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add] at hard
  unfold level at *
  omega

theorem density_le (pos : 0 < a) (le : a ≤ b) (mono : u ≤ v) (i : ℕ) :
    load u b i ≤ load v a i := by
  apply (density pos le u i).trans
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ mono)) _

theorem forward (pos : 0 < a) (lt : a < b) (hb : 0 < G.lift b)
    (step : j ≤ v) (more : i + (v - j) < u) :
    load (G.period - level G a) a i + load (G.period - level G b) b v + G.lift b <
      load (G.period - level G a) a u + load (G.period - level G b) b j := by
  let c := G.period - level G a
  let e := G.period - level G b
  have h : 0 < G.lift a := hb.trans_le (G.decreasing lt.le)
  have room : a * G.lift a ≤ c := by have := level_fits h; unfold c; omega
  have r := load_mono c a (show i + (v - j) + 1 ≤ u by omega)
  change load c a i + load e b v + G.lift b < load c a u + load e b j
  rcases step.eq_or_lt with same|strict
  · have dec : G.lift b ≤ G.lift a := G.decreasing lt.le
    have l := extra pos room i
    subst v
    rw [Nat.sub_self, Nat.add_zero] at r
    omega
  let t := v - j
  have positive : 1 ≤ t := by unfold t; omega
  have mono : e ≤ c := Nat.sub_le_sub_left (G.rising lt.le) _
  have unit : G.lift b ≤ e / b :=
    (Nat.le_div_iff_mul_le (pos.trans lt)).mpr (by
      rw [Nat.mul_comm]; have := level_fits hb; unfold e; omega)
  have f := superadd c a i (t + 1)
  have up := upper (pos.trans lt) e j t
  rw [show j + t=v by unfold t; omega] at up
  rw [Nat.add_assoc] at r
  have boost : load e b t + G.lift b + 2 ≤ load c a (t + 1) := by
    have fill : e + (G.lift b + 1) * a ≤ 2 * c + (b - a) * G.lift b := pair_level lt hb
    have small : G.lift b ≤ e * t / b := unit.trans
      (Nat.div_le_div_right (Nat.le_mul_of_pos_right _ positive))
    have cap : e * t / b * a + (b - a) * G.lift b ≤ e * t := by
      have base := Nat.div_mul_le_self (e * t) b
      have aux := Nat.mul_le_mul_left (b - a) small
      have eq : e * t / b * a + (b - a) * (e * t / b) = e * t / b * b := by
        rw [Nat.mul_comm (b - a), ← Nat.mul_add, Nat.add_sub_of_le lt.le]
      omega
    have more := Nat.mul_le_mul_right (t - 1) mono
    have le : e * t / b + (G.lift b + 1) ≤ c * (t + 1) / a := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.add_mul]
      have decomp (x : ℕ) : x * (t - 1) + x=x * t := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel positive]
      have dc := decomp c
      have de := decomp e
      rw [Nat.mul_succ]
      omega
    unfold load
    omega
  change load c a (i + (t + 1)) ≤ load c a u at r
  omega

theorem shift (pos : 0 < a) (bound : i ≤ a) (p : u ≤ v) :
    load v a i ≤ load u a i + (v - u) := by
  have t := Nat.mul_le_mul_left (v - u) bound
  have l : v * i ≤ u * i + (v - u) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel p, Nat.add_mul]
    omega
  have h : v * i / a ≤ (u * i + (v - u) * a) / a := Nat.div_le_div_right l
  rw [Nat.add_mul_div_right _ _ pos] at h
  unfold load
  omega

end B0029.Blocks
