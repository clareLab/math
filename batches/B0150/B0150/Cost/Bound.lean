module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0150

open Real

theorem logb_one_add_add_le {C C₁ H Λ ε B M : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hH0 : 0 ≤ H) (hΛ : 0 ≤ Λ) (hHΛ : H ≤ C₁ * log 2 * Λ) (hB0 : 0 ≤ B)
    (hB : B ≤ 16 / ε * exp ((C / 2 + 2) * (1 + 16 * H / ε ^ 2) + 1)) (hM0 : 0 ≤ M)
    (hM : M ≤ 4 / ε ^ 2 * B ^ 2 + 2) :
    logb 2 (1 + M + B) ≤
      ((log 8 + 2 * log 16 + 2 + C + 4) / log 2 + 16 * (C + 4) * C₁ + 4) *
        (1 + Λ / ε ^ 2 + logb 2 (1 / ε)) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  set h := 1 + 16 * H / ε ^ 2 with hh
  have hh1 : 1 ≤ h := by
    have : 0 ≤ 16 * H / ε ^ 2 := div_nonneg (by linarith) hε2.le
    linarith
  set Y := (C / 2 + 2) * h + 1 with hY
  have hY0 : 0 ≤ Y := by nlinarith
  set Bb := 16 / ε * exp Y with hBb
  have h16 : 16 ≤ 16 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hBb1 : 1 ≤ Bb := by
    have := one_le_exp hY0
    nlinarith
  set Q := Bb ^ 2 / ε ^ 2 with hQ
  have hBbQ : Bb ^ 2 ≤ Q := by
    rw [hQ, le_div_iff₀ hε2]
    nlinarith [mul_le_mul_of_nonneg_left hε21 (sq_nonneg Bb)]
  have hQ1 : 1 ≤ Q := by nlinarith
  have hBQ : B ≤ Q := by nlinarith
  have hMQ : M ≤ 4 * Q + 2 := by
    have h1 : B ^ 2 ≤ Bb ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h2 : B ^ 2 / ε ^ 2 ≤ Q := div_le_div_of_nonneg_right h1 hε2.le
    have e1 : 4 / ε ^ 2 * B ^ 2 = 4 * (B ^ 2 / ε ^ 2) := by ring
    linarith
  have hX : 1 + M + B ≤ 8 * Q := by linarith
  have hXpos : 0 < 1 + M + B := by linarith
  have hBbpos : 0 < Bb := by linarith
  have hlogBb : log Bb = log 16 - log ε + Y := by
    rw [hBb, log_mul (div_pos (by norm_num) hε0).ne' (exp_pos Y).ne',
      log_div (by norm_num) hε0.ne', log_exp]
  have hlogQ : log Q = 2 * log Bb - 2 * log ε := by
    rw [hQ, log_div (pow_pos hBbpos 2).ne' hε2.ne', log_pow, log_pow]
    norm_num
  have hlogX : log (1 + M + B) ≤ log 8 + 2 * log 16 + 2 * Y - 4 * log ε := by
    calc log (1 + M + B) ≤ log (8 * Q) := log_le_log hXpos hX
      _ = log 8 + log Q := log_mul (by norm_num) (by linarith)
      _ = log 8 + 2 * log 16 + 2 * Y - 4 * log ε := by rw [hlogQ, hlogBb]; ring
  have key : log (1 + M + B) ≤ (log 8 + 2 * log 16 + 2 + C + 4) +
      16 * (C + 4) * C₁ * log 2 * (Λ / ε ^ 2) + 4 * (-log ε) := by
    have e2 : 2 * Y = (C + 4) + 16 * (C + 4) * (H / ε ^ 2) + 2 := by
      rw [hY, hh]
      ring
    have e3 : 16 * (C + 4) * (H / ε ^ 2) ≤ 16 * (C + 4) * C₁ * log 2 * (Λ / ε ^ 2) := by
      have h1 : H / ε ^ 2 ≤ C₁ * log 2 * Λ / ε ^ 2 := div_le_div_of_nonneg_right hHΛ hε2.le
      have h4 : 0 ≤ 16 * (C + 4) := by linarith
      calc 16 * (C + 4) * (H / ε ^ 2) ≤ 16 * (C + 4) * (C₁ * log 2 * Λ / ε ^ 2) :=
            mul_le_mul_of_nonneg_left h1 h4
        _ = 16 * (C + 4) * C₁ * log 2 * (Λ / ε ^ 2) := by ring
    linarith
  have hℓ0 : 0 ≤ logb 2 (1 / ε) :=
    logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
  have hℓ : logb 2 (1 / ε) * log 2 = -log ε := by
    rw [logb, div_mul_cancel₀ _ hl2.ne', one_div, log_inv]
  have hA0 : 0 ≤ (log 8 + 2 * log 16 + 2 + C + 4) / log 2 := by
    have : 0 ≤ log 8 := log_nonneg (by norm_num)
    have : 0 ≤ log 16 := log_nonneg (by norm_num)
    exact div_nonneg (by linarith) hl2.le
  have hA : (log 8 + 2 * log 16 + 2 + C + 4) / log 2 * log 2 =
      log 8 + 2 * log 16 + 2 + C + 4 := div_mul_cancel₀ _ hl2.ne'
  have hL : 0 ≤ Λ / ε ^ 2 := div_nonneg hΛ hε2.le
  have hP : 0 ≤ 16 * (C + 4) * C₁ := by positivity
  have hmid : logb 2 (1 + M + B) ≤ (log 8 + 2 * log 16 + 2 + C + 4) / log 2 +
      16 * (C + 4) * C₁ * (Λ / ε ^ 2) + 4 * logb 2 (1 / ε) := by
    have hX2 : logb 2 (1 + M + B) = log (1 + M + B) / log 2 := rfl
    rw [hX2, div_le_iff₀ hl2]
    have e : ((log 8 + 2 * log 16 + 2 + C + 4) / log 2 + 16 * (C + 4) * C₁ * (Λ / ε ^ 2) +
        4 * logb 2 (1 / ε)) * log 2 = (log 8 + 2 * log 16 + 2 + C + 4) / log 2 * log 2 +
          16 * (C + 4) * C₁ * log 2 * (Λ / ε ^ 2) + 4 * (logb 2 (1 / ε) * log 2) := by ring
    rw [e, hA, hℓ]
    linarith [key]
  refine hmid.trans ?_
  nlinarith [mul_nonneg hA0 hL, mul_nonneg hA0 hℓ0, mul_nonneg hP hℓ0, mul_nonneg hP hL]

end B0150
