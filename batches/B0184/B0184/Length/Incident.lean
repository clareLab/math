module

public import B0184.Length.Power

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem scale_odds (h : ScaleAtLeastSixtyFour ε) : OddsAtLeastSixteen ε := by
  obtain ⟨he, h1, hl⟩ := h
  have hh := (Real.le_log_iff_exp_le (show 0 < 1 / ε by positivity)).mp hl
  have hb : 65 ≤ 1 / ε := by linarith [Real.add_one_le_exp 64]
  rw [le_div_iff₀ he] at hb
  refine ⟨he, h1, ?_⟩
  rw [odds, le_div_iff₀ (by positivity)]
  linarith

theorem small_product (h : ScaleAtLeastSixtyFour ε)
    (hr : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    m * ε ≤ 1 / 4096 ∧ m * ε * logScale ε ≤ 1 / 64 := by
  have hl := h.2.2
  have hp : 0 < logScale ε := by linarith
  rw [le_div_iff₀ (by positivity)] at hr
  have he := h.1
  constructor
  · have := mul_le_mul_of_nonneg_left (show 4096 ≤ logScale ε ^ 2 by nlinarith)
      (show 0 ≤ (m : ℝ) * ε by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_left hl (show 0 ≤ (m : ℝ) * ε * logScale ε by positivity)
    linarith

theorem row_power_bound (he : 0 < ε) (h1 : ε < 1) (hr : (m : ℝ) * ε ≤ 1 / 4096) :
    ((1 - ε) / 2 + ε) ^ m ≤ (1 + 8 * (m * ε)) * ((1 - ε) / 2) ^ m := by
  by_cases hm : m = 0
  · simp [hm]
  have hb : 0 ≤ (1 - ε) / 2 := by linarith
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  have he' : ε ≤ 1 / 4096 := by nlinarith
  have hh := one_add_le_pow_of_two_add_nonneg (a := -(4 * ε)) (by linarith) m
  have hp : 0 < 1 + (m : ℝ) * -(4 * ε) := by linarith
  have h0 : 0 ≤ 1 + -(4 * ε) := by
    have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr
      (show 1 ≤ m by omega) : (1 : ℝ) ≤ m) he.le
    linarith
  have hx : ((1 - ε) / 2 + ε) * (1 + -(4 * ε)) ≤ (1 - ε) / 2 := by nlinarith
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) h0) hx m
  rw [mul_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((1 - ε) / 2 + ε) ^ m by positivity)
  have hc : 1 ≤ (1 + 8 * (m * ε)) * (1 + (m : ℝ) * -(4 * ε)) := by
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (m : ℝ) * ε by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hmul, hpow, mul_le_mul_of_nonneg_right hc (pow_nonneg hb m)]

theorem incident_small (he : 0 < ε) (h1 : ε < 1) (hr : (m : ℝ) * ε ≤ 1 / 4096) (i : Bits m) :
    ∑ e ∈ incidentCells (power (flippedErasure ε) m) i, power (flippedErasure ε) m e ≤
      16 * (m * ε) * ((1 - ε) / 2) ^ m := by
  have hp := isLaw_flipped he h1
  have hq : IsLaw (transpose (flippedErasure ε)) := by
    refine ⟨fun z => hp.1 (z.2, z.1), ?_⟩
    simp [Fintype.sum_prod_type, transpose, flippedErasure, erasure]
    ring
  have hb : 0 ≤ (1 - ε) / 2 + ε := by linarith
  have hx := (power_sum_le hp hb (by
    intro b
    cases b <;> simp [flippedErasure, erasure] <;> linarith) i).trans (row_power_bound he h1 hr)
  have hy : ∑ j, power (flippedErasure ε) m (j, i) ≤
      (1 + 8 * (m * ε)) * ((1 - ε) / 2) ^ m :=
    (power_sum_le hq hb (by
      intro b
      cases b <;> simp [transpose, flippedErasure, erasure]
      linarith) i).trans
      (row_power_bound he h1 hr)
  have hP := isLaw_power hp m
  rw [sum_row_split hP.1 i _ (fun _ h => h), power_diagonal] at hx
  rw [sum_col_split hP.1 i _ (fun _ h => h), power_diagonal] at hy
  rw [incidentCells_split]
  linarith

end Length

end B0184
