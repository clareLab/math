module

public import B0162.ReedMullerBound

@[expose] public section

namespace B0162

open Finset

theorem logb_two_one_add_le {w : ℝ} (hw : 32 ≤ w) : Real.logb 2 (1 + w) ≤ w / 4 := by
  have h1 : 1 + w ≤ (1 + w / 16) ^ 4 := by nlinarith [sq_nonneg w, sq_nonneg (w / 16)]
  have h2 : Real.logb 2 (1 + w) ≤ Real.logb 2 ((1 + w / 16) ^ 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) h1
  rw [Real.logb_pow] at h2
  have h3 := logb_two_le_sub_one (u := 1 + w / 16) (by linarith)
  push_cast at h2
  linarith

theorem logb_two_exp_le : Real.logb 2 (Real.exp 1) ≤ 3 / 2 := by
  have he := Real.exp_one_lt_d9
  have h : Real.exp 1 ≤ 2 ^ ((3 : ℝ) / 2) := by
    have e : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [e]
    have hs : (1.41 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  calc Real.logb 2 (Real.exp 1) ≤ Real.logb 2 (2 ^ ((3 : ℝ) / 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.exp_pos 1) h
    _ = 3 / 2 := by rw [Real.logb_rpow (by norm_num) (by norm_num)]

theorem logb_two_natCast_le (d : ℕ) (hd : 1 ≤ d) : Real.logb 2 d ≤ d := by
  have h : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hd) h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  exact this

theorem logb_two_eight_div {ε : ℝ} (hε : 0 < ε) :
    Real.logb 2 (8 / ε) = 3 + Real.logb 2 (1 / ε) := by
  rw [show 8 / ε = 2 ^ 3 * (1 / ε) by ring, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem hashing_condition {d t : ℕ} {ε δ s : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hs : 0 ≤ s)
    (ht : s + 32 * (d * Real.logb 2 (2 + s / d) + Real.logb 2 (1 / ε) +
      Real.logb 2 (1 / δ)) ≤ t) :
    128 * Real.log 2 * d * ((t + 1 + ⌈s + Real.logb 2 (8 / ε)⌉₊ : ℕ) : ℝ) *
      reedMullerDim t d < 2 ^ ((t : ℝ) - s) * δ * ε ^ 2 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set u := 2 + s / d with hu
  have hu2 : 2 ≤ u := by have : 0 ≤ s / d := div_nonneg hs hd0.le; linarith
  set Lu := Real.logb 2 u
  set E := Real.logb 2 (1 / ε)
  set Δ := Real.logb 2 (1 / δ)
  have hLu : 1 ≤ Lu := one_le_logb_two hu2
  have hE : 1 ≤ E := one_le_logb_two (by rw [le_div_iff₀ hε]; linarith)
  have hΔ : 1 ≤ Δ := one_le_logb_two (by rw [le_div_iff₀ hδ]; linarith)
  set y := (t : ℝ) - s with hy
  have hy32 : 32 * (d * Lu + E + Δ) ≤ y := by linarith
  have hdLu : (d : ℝ) ≤ d * Lu := by nlinarith
  have htR : (d : ℝ) ≤ t := by nlinarith
  have hdt : d ≤ t := by exact_mod_cast htR
  have htpos : (0 : ℝ) < t := by linarith
  set b₀ := ⌈s + Real.logb 2 (8 / ε)⌉₊
  have hb₀ : (b₀ : ℝ) < s + 3 + E + 1 := by
    have : (b₀ : ℝ) < s + Real.logb 2 (8 / ε) + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ s + Real.logb 2 (8 / ε) by
        rw [logb_two_eight_div hε]; linarith)
    have e := logb_two_eight_div hε
    linarith
  have hT : ((t + 1 + b₀ : ℕ) : ℝ) ≤ 2 * t := by
    push_cast
    linarith
  have hR := reedMullerDim_le_exp hd hdt
  have hRpos : (0 : ℝ) < reedMullerDim t d := by
    have : 1 ≤ reedMullerDim t d := by
      unfold reedMullerDim
      exact le_trans (by simp) (single_le_sum (f := fun j => t.choose j)
        (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.succ_pos _)))
    exact_mod_cast this
  set r : ℝ := t / d with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hd0]; linarith
  have hrpos : 0 < r := by linarith
  have htr : (t : ℝ) = d * r := by rw [hr]; field_simp
  set Z : ℝ := 256 * d * t * (Real.exp 1 * t / d) ^ d with hZ
  have hlog2 := Real.log_two_lt_d9
  have hLZ : 128 * Real.log 2 * d * ((t + 1 + b₀ : ℕ) : ℝ) * reedMullerDim t d < Z := by
    have h1 : 128 * Real.log 2 * d * ((t + 1 + b₀ : ℕ) : ℝ) ≤ 128 * Real.log 2 * d * (2 * t) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : 128 * Real.log 2 * d * (2 * t) < 256 * d * t := by
      have hdt0 : (0 : ℝ) < d * t := by positivity
      have := mul_lt_mul_of_pos_right (show Real.log 2 < 1 by linarith) hdt0
      linarith
    have h3 : (reedMullerDim t d : ℝ) ≤ (Real.exp 1 * t / d) ^ d := hR
    calc 128 * Real.log 2 * d * ((t + 1 + b₀ : ℕ) : ℝ) * reedMullerDim t d ≤
        128 * Real.log 2 * d * (2 * t) * reedMullerDim t d :=
          mul_le_mul_of_nonneg_right h1 hRpos.le
      _ < 256 * d * t * reedMullerDim t d := mul_lt_mul_of_pos_right h2 hRpos
      _ ≤ Z := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hZpos : 0 < Z := by positivity
  set w := y / d with hw
  have hw32 : 32 ≤ w := by rw [hw, le_div_iff₀ hd0]; nlinarith
  have hwy : d * w = y := by rw [hw]; field_simp
  have hr_le : r ≤ u * (1 + w) := by
    have : r = s / d + w := by rw [hr, hw, hy]; field_simp; ring
    rw [this, hu]
    have h0 : 0 ≤ s / d := div_nonneg hs hd0.le
    nlinarith
  have hLr : Real.logb 2 r ≤ Lu + Real.logb 2 (1 + w) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hrpos hr_le
    rwa [Real.logb_mul (by linarith) (by linarith)] at this
  have hLr0 : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr1
  have hLw := logb_two_one_add_le hw32
  have hLd := logb_two_natCast_le d hd
  have hLe := logb_two_exp_le
  have hlogZ : Real.logb 2 Z = 8 + 2 * Real.logb 2 d + Real.logb 2 r +
      d * (Real.logb 2 (Real.exp 1) + Real.logb 2 r) := by
    have e1 : Z = 2 ^ 8 * (d * (d * r)) * (Real.exp 1 * r) ^ d := by
      have e : Real.exp 1 * t / d = Real.exp 1 * r := by rw [hr]; ring
      rw [hZ, e, htr]
      ring
    rw [e1, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_mul (by positivity) (by positivity)]
    push_cast
    ring
  have hRHSpos : 0 < (2 : ℝ) ^ y * δ * ε ^ 2 := by positivity
  have hlogR : Real.logb 2 ((2 : ℝ) ^ y * δ * ε ^ 2) = y - Δ - 2 * E := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]
    have h1 : Real.logb 2 δ = -Δ := by
      rw [show Δ = Real.logb 2 (1 / δ) from rfl, one_div, Real.logb_inv]
      ring
    have h2 : Real.logb 2 ε = -E := by
      rw [show E = Real.logb 2 (1 / ε) from rfl, one_div, Real.logb_inv]
      ring
    rw [h1, h2]
    push_cast
    ring
  have hL1w0 : 0 ≤ Real.logb 2 (1 + w) := Real.logb_nonneg (by norm_num) (by linarith)
  have hLu0 : 0 ≤ Lu := by linarith
  have hA : 2 * ((d : ℝ) * Real.logb 2 (1 + w)) ≤ y / 2 := by
    rw [← hwy]
    calc 2 * ((d : ℝ) * Real.logb 2 (1 + w)) ≤ 2 * ((d : ℝ) * (w / 4)) := by gcongr
      _ = d * w / 2 := by ring
  have hB : (d : ℝ) * Real.logb 2 r ≤ d * Lu + d * Real.logb 2 (1 + w) := by
    calc (d : ℝ) * Real.logb 2 r ≤ d * (Lu + Real.logb 2 (1 + w)) :=
          mul_le_mul_of_nonneg_left hLr hd0.le
      _ = d * Lu + d * Real.logb 2 (1 + w) := by ring
  have hC : Real.logb 2 r ≤ d * Lu + d * Real.logb 2 (1 + w) := by
    have h1 : Lu ≤ d * Lu := le_mul_of_one_le_left hLu0 hdR
    have h2 : Real.logb 2 (1 + w) ≤ d * Real.logb 2 (1 + w) := le_mul_of_one_le_left hL1w0 hdR
    linarith
  have hDe : (d : ℝ) * Real.logb 2 (Real.exp 1) ≤ 3 / 2 * d := by
    have := mul_le_mul_of_nonneg_left hLe hd0.le
    linarith
  have hmain : Real.logb 2 Z ≤ Real.logb 2 ((2 : ℝ) ^ y * δ * ε ^ 2) := by
    rw [hlogZ, hlogR, mul_add]
    linarith
  have hZle : Z ≤ (2 : ℝ) ^ y * δ * ε ^ 2 :=
    (Real.logb_le_logb (by norm_num) hZpos hRHSpos).1 hmain
  exact lt_of_lt_of_le hLZ hZle

end B0162
