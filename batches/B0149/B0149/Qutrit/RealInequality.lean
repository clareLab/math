module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0149

theorem power_sum_quartic_bound (u0 u1 u2 : ℝ) (h : u0 + u1 + u2 = 1) :
    5 / 9 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) + 5 / 81 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 - 1 / 3) ≤
      2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ^ 2 - (u0 ^ 4 + u1 ^ 4 + u2 ^ 4) := by
  have hu2 : u2 = 1 - u0 - u1 := by linarith
  subst hu2
  obtain ⟨v, hv⟩ : ∃ v : ℝ,
      v = (u0 - 1 / 3) ^ 2 + (u1 - 1 / 3) ^ 2 + (2 / 3 - u0 - u1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ,
      P = (u0 - 1 / 3) ^ 3 + (u1 - 1 / 3) ^ 3 + (2 / 3 - u0 - u1) ^ 3 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    positivity
  have hdisc : v ^ 3 - 6 * P ^ 2 = 2 * (((u0 - 1 / 3) - (u1 - 1 / 3)) *
      ((u1 - 1 / 3) - (2 / 3 - u0 - u1)) * ((2 / 3 - u0 - u1) - (u0 - 1 / 3))) ^ 2 := by
    rw [hv, hP]
    ring
  have hP2 : 6 * P ^ 2 ≤ v ^ 3 := by
    have := sq_nonneg (((u0 - 1 / 3) - (u1 - 1 / 3)) *
      ((u1 - 1 / 3) - (2 / 3 - u0 - u1)) * ((2 / 3 - u0 - u1) - (u0 - 1 / 3)))
    linarith
  have hb : 0 ≤ v / 27 + 9 * v ^ 2 / 8 := by positivity
  have hsq : P ^ 2 ≤ (v / 27 + 9 * v ^ 2 / 8) ^ 2 := by
    nlinarith [sq_nonneg (v / 27 - 9 * v ^ 2 / 8)]
  have hPb : P ≤ v / 27 + 9 * v ^ 2 / 8 := (abs_le_of_sq_le_sq' hsq hb).2
  have key : 2 * (u0 ^ 2 + u1 ^ 2 + (1 - u0 - u1) ^ 2) ^ 2 -
      (u0 ^ 4 + u1 ^ 4 + (1 - u0 - u1) ^ 4) -
        (5 / 9 * (u0 ^ 2 + u1 ^ 2 + (1 - u0 - u1) ^ 2) +
          5 / 81 * (u0 ^ 2 + u1 ^ 2 + (1 - u0 - u1) ^ 2 - 1 / 3)) =
      4 / 81 * v + 3 / 2 * v ^ 2 - 4 / 3 * P := by
    rw [hv, hP]
    ring
  linarith

theorem sum_sq_le_of_le (a b d c : ℝ) (hd : 0 ≤ d) (hda : d ≤ a) (hdb : d ≤ b) (hac : a ≤ c)
    (hbc : b ≤ c) (hT : 3 * c ≤ 2 * (a + b + d)) :
    a ^ 2 + b ^ 2 + d ^ 2 ≤ c ^ 2 + (a + b + d - c) ^ 2 := by
  have h1 : 0 ≤ a + b - c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hac) (sub_nonneg.2 hbc), mul_nonneg hd h1]

theorem eigenvalue_bound (u0 u1 u2 l0 l1 l2 : ℝ) (hu : u0 + u1 + u2 = 1) (h0 : 0 ≤ l0)
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (htr : l0 + l1 + l2 = 3 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2))
    (htr2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 =
      3 * (2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ^ 2 - (u0 ^ 4 + u1 ^ 4 + u2 ^ 4))) :
    14 / 25 ≤ l0 ∨ 14 / 25 ≤ l1 ∨ 14 / 25 ≤ l2 := by
  have hq := power_sum_quartic_bound u0 u1 u2 hu
  have hs : 1 / 3 ≤ u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
    nlinarith [sq_nonneg (u0 - 1 / 3), sq_nonneg (u1 - 1 / 3), sq_nonneg (u2 - 1 / 3)]
  by_contra hcon
  push Not at hcon
  obtain ⟨a0, a1, a2⟩ := hcon
  have hsq : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 ≤ 14 / 25 * (l0 + l1 + l2) := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 a0.le), mul_nonneg h1 (sub_nonneg.2 a1.le),
      mul_nonneg h2 (sub_nonneg.2 a2.le)]
  rcases le_or_gt (1 / 36) (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 - 1 / 3) with hv | hv
  · linarith
  · have hT1 : 1 ≤ l0 + l1 + l2 := by linarith
    have hT2 : l0 + l1 + l2 ≤ 13 / 12 := by linarith
    have hlow : 5 / 9 * (l0 + l1 + l2) ≤ l0 ^ 2 + l1 ^ 2 + l2 ^ 2 := by linarith
    have hup : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 ≤ (14 / 25) ^ 2 + (l0 + l1 + l2 - 14 / 25) ^ 2 := by
      rcases le_total l0 l1 with h01 | h01
      · rcases le_total l0 l2 with h02 | h02
        · have := sum_sq_le_of_le l1 l2 l0 (14 / 25) h0 h01 h02 a1.le a2.le (by linarith)
          linarith
        · have := sum_sq_le_of_le l0 l1 l2 (14 / 25) h2 h02 (h02.trans h01) a0.le a1.le
            (by linarith)
          linarith
      · rcases le_total l1 l2 with h12 | h12
        · have := sum_sq_le_of_le l0 l2 l1 (14 / 25) h1 h01 h12 a0.le a2.le (by linarith)
          linarith
        · have := sum_sq_le_of_le l0 l1 l2 (14 / 25) h2 (h12.trans h01) h12 a0.le a1.le
            (by linarith)
          linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hT1) (sub_nonneg.2 hT2)]

theorem eigenvalue_bound_homogeneous (u0 u1 u2 l0 l1 l2 : ℝ) (h0 : 0 ≤ l0) (h1 : 0 ≤ l1)
    (h2 : 0 ≤ l2) (htr : l0 + l1 + l2 = 3 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2))
    (htr2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 =
      3 * (2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ^ 2 - (u0 ^ 4 + u1 ^ 4 + u2 ^ 4))) :
    14 / 25 * (u0 + u1 + u2) ^ 2 ≤ l0 ∨ 14 / 25 * (u0 + u1 + u2) ^ 2 ≤ l1 ∨
      14 / 25 * (u0 + u1 + u2) ^ 2 ≤ l2 := by
  by_cases ht : u0 + u1 + u2 = 0
  · left
    rw [ht]
    linarith
  · set t := u0 + u1 + u2 with htdef
    have ht2 : 0 < t ^ 2 := by positivity
    have hu : u0 / t + u1 / t + u2 / t = 1 := by
      rw [show u0 / t + u1 / t + u2 / t = (u0 + u1 + u2) / t by ring, ← htdef, div_self ht]
    have htr' : l0 / t ^ 2 + l1 / t ^ 2 + l2 / t ^ 2 =
        3 * ((u0 / t) ^ 2 + (u1 / t) ^ 2 + (u2 / t) ^ 2) := by
      rw [show l0 / t ^ 2 + l1 / t ^ 2 + l2 / t ^ 2 = (l0 + l1 + l2) / t ^ 2 by ring, htr]
      ring_nf
    have htr2' : (l0 / t ^ 2) ^ 2 + (l1 / t ^ 2) ^ 2 + (l2 / t ^ 2) ^ 2 =
        3 * (2 * ((u0 / t) ^ 2 + (u1 / t) ^ 2 + (u2 / t) ^ 2) ^ 2 -
          ((u0 / t) ^ 4 + (u1 / t) ^ 4 + (u2 / t) ^ 4)) := by
      rw [show (l0 / t ^ 2) ^ 2 + (l1 / t ^ 2) ^ 2 + (l2 / t ^ 2) ^ 2 =
        (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) / (t ^ 2) ^ 2 by ring_nf, htr2]
      ring_nf
    rcases eigenvalue_bound _ _ _ _ _ _ hu (div_nonneg h0 ht2.le) (div_nonneg h1 ht2.le)
      (div_nonneg h2 ht2.le) htr' htr2' with h | h | h
    · exact Or.inl (by rwa [le_div_iff₀ ht2] at h)
    · exact Or.inr (Or.inl (by rwa [le_div_iff₀ ht2] at h))
    · exact Or.inr (Or.inr (by rwa [le_div_iff₀ ht2] at h))

end B0149
