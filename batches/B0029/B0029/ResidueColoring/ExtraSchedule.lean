module

public import B0029.Partition
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0029.ResidueColoring
open Finset

def baseModulus (d : ℕ) := ((d + 1) * (d + 3)) / 2
def baseExtra (d a : ℕ) := d - a / 2
structure ExtraSchedule where
  modulus : ℕ
  extra : ℕ → ℕ
  modulus_pos : 0 < modulus
  extra_anti : ∀ {a b}, a ≤ b → extra b ≤ extra a
  add_extra_mono : ∀ {a b}, a ≤ b → a + extra a ≤ b + extra b
  extra_bound : ∀ {a}, 0 < extra a → a + extra a + a * extra a ≤ modulus
  extra_bound_of_eq : ∀ {a b}, a < b → 0 < extra b → extra b = extra a →
    a * (extra a + 2) ≤ modulus + 1

variable {a b d i j u v : ℕ}

theorem baseModulus_ge (d : ℕ) : d ^ 2 + 4 * d + 2 ≤ 2 * baseModulus d := by
  unfold baseModulus
  rw [show (d + 1) * (d + 3) = d ^ 2 + 4 * d + 3 by ring]
  omega

theorem baseExtra_bound (h : 0 < baseExtra d a) :
    a + baseExtra d a + a * baseExtra d a ≤ baseModulus d := by
  have large := baseModulus_ge d
  have le : 2 * baseExtra d a + a ≤ 2 * d + 1 := by unfold baseExtra at *; omega
  nlinarith [Nat.mul_le_mul_left (a + 1) le, sq_nonneg ((a : ℤ) - d - 1)]

def baseSchedule (d : ℕ) : ExtraSchedule where
  modulus := baseModulus d
  extra := baseExtra d
  modulus_pos := by have := baseModulus_ge d; omega
  extra_anti := by intros; unfold baseExtra; omega
  add_extra_mono := by intros; unfold baseExtra; omega
  extra_bound := baseExtra_bound
  extra_bound_of_eq := by
    intro a b lt hb eq
    have twice : 2 * baseExtra d a + a = 2 * d := by unfold baseExtra at *; omega
    have := baseModulus_ge d
    zify at twice this ⊢
    nlinarith [sq_nonneg ((a : ℤ) - d - 2), congrArg (· * (a : ℤ)) twice]

def targetCard (G : ExtraSchedule) (a : ℕ) := a + G.extra a
def upperEndAt (G : ExtraSchedule) (A : Finset ℕ) := upperOf G.modulus (targetCard G A.card) A

variable {G : ExtraSchedule}

theorem targetCard_bound (h : 0 < G.extra a) : targetCard G a + a * G.extra a ≤ G.modulus :=
  G.extra_bound h

theorem targetCard_pair (lt : a < b) (hb : 0 < G.extra b) :
    G.modulus - targetCard G b + (G.extra b + 1) * a ≤
      2 * (G.modulus - targetCard G a) + (b - a) * G.extra b := by
  have h : 0 < G.extra a := hb.trans_le (G.extra_anti lt.le)
  have mono : targetCard G a ≤ targetCard G b := G.add_extra_mono lt.le
  have fits := targetCard_bound h
  have big := targetCard_bound hb
  by_cases dec : G.extra b < G.extra a
  · have step := Nat.mul_le_mul_right a (show G.extra b + 1 ≤ G.extra a from dec)
    rw [Nat.mul_comm (G.extra a)] at step
    omega
  have eq : G.extra b = G.extra a := le_antisymm (G.extra_anti lt.le) (le_of_not_gt dec)
  have hard := G.extra_bound_of_eq lt hb eq
  have free : G.extra b ≤ (b - a) * G.extra b := Nat.le_mul_of_pos_left _ (by omega)
  rw [eq] at free
  rw [eq, Nat.mul_comm (G.extra a + 1), Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add] at hard
  unfold targetCard at *
  omega

theorem scaledCount_le_of_le (pos : 0 < a) (le : a ≤ b) (mono : u ≤ v) (i : ℕ) :
    scaledCount u b i ≤ scaledCount v a i := by
  apply (scaledCount_anti_den pos le u i).trans
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ mono)) _

theorem scaledCount_extra_lt (pos : 0 < a) (lt : a < b) (hb : 0 < G.extra b)
    (step : j ≤ v) (more : i + (v - j) < u) :
    scaledCount (G.modulus - targetCard G a) a i +
        scaledCount (G.modulus - targetCard G b) b v + G.extra b <
      scaledCount (G.modulus - targetCard G a) a u +
        scaledCount (G.modulus - targetCard G b) b j := by
  let c := G.modulus - targetCard G a
  let e := G.modulus - targetCard G b
  have h : 0 < G.extra a := hb.trans_le (G.extra_anti lt.le)
  have hle : a * G.extra a ≤ c := by have := targetCard_bound h; unfold c; omega
  have r := scaledCount_mono c a (show i + (v - j) + 1 ≤ u by omega)
  change scaledCount c a i + scaledCount e b v + G.extra b < scaledCount c a u + scaledCount e b j
  rcases step.eq_or_lt with same|strict
  · have dec : G.extra b ≤ G.extra a := G.extra_anti lt.le
    have l := scaledCount_succ_ge pos hle i
    subst v
    rw [Nat.sub_self, Nat.add_zero] at r
    omega
  let t := v - j
  have positive : 1 ≤ t := by unfold t; omega
  have mono : e ≤ c := Nat.sub_le_sub_left (G.add_extra_mono lt.le) _
  have unit : G.extra b ≤ e / b :=
    (Nat.le_div_iff_mul_le (pos.trans lt)).mpr (by
      rw [Nat.mul_comm]; have := targetCard_bound hb; unfold e; omega)
  have f := scaledCount_superadd c a i (t + 1)
  have up := scaledCount_subadd (pos.trans lt) e j t
  rw [show j + t=v by unfold t; omega] at up
  rw [Nat.add_assoc] at r
  have boost : scaledCount e b t + G.extra b + 2 ≤ scaledCount c a (t + 1) := by
    have fill : e + (G.extra b + 1) * a ≤ 2 * c + (b - a) * G.extra b := targetCard_pair lt hb
    have small : G.extra b ≤ e * t / b := unit.trans
      (Nat.div_le_div_right (Nat.le_mul_of_pos_right _ positive))
    have cap : e * t / b * a + (b - a) * G.extra b ≤ e * t := by
      have base := Nat.div_mul_le_self (e * t) b
      have aux := Nat.mul_le_mul_left (b - a) small
      have eq : e * t / b * a + (b - a) * (e * t / b) = e * t / b * b := by
        rw [Nat.mul_comm (b - a), ← Nat.mul_add, Nat.add_sub_of_le lt.le]
      omega
    have more := Nat.mul_le_mul_right (t - 1) mono
    have le : e * t / b + (G.extra b + 1) ≤ c * (t + 1) / a := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.add_mul]
      have decomp (x : ℕ) : x * (t - 1) + x=x * t := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel positive]
      have dc := decomp c
      have de := decomp e
      rw [Nat.mul_succ]
      omega
    unfold scaledCount
    omega
  change scaledCount c a (i + (t + 1)) ≤ scaledCount c a u at r
  omega

theorem scaledCount_le_add (pos : 0 < a) (bound : i ≤ a) (p : u ≤ v) :
    scaledCount v a i ≤ scaledCount u a i + (v - u) := by
  have t := Nat.mul_le_mul_left (v - u) bound
  have l : v * i ≤ u * i + (v - u) * a := by
    conv_lhs => rw [← Nat.sub_add_cancel p, Nat.add_mul]
    omega
  have h : v * i / a ≤ (u * i + (v - u) * a) / a := Nat.div_le_div_right l
  rw [Nat.add_mul_div_right _ _ pos] at h
  unfold scaledCount
  omega

end B0029.ResidueColoring
