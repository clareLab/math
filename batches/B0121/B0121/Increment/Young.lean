module

public import B0121.Increment.SinePower
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0121

open Real

theorem pow_succ_le_add_pow (d : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((d : ℝ) + 1) ^ (d + 1) * (u ^ d * v) ≤ (d * u + v) ^ (d + 1) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := d / (d + 1)) (w₂ := 1 / (d + 1))
    (p₁ := u) (p₂ := v) (by positivity) (by positivity) hu hv (by field_simp)
  have h2 := pow_le_pow_left₀ (by positivity) h (d + 1)
  have e1 : (u ^ ((d : ℝ) / (d + 1)) * v ^ (1 / ((d : ℝ) + 1))) ^ (d + 1) = u ^ d * v := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (v ^ _), ← Real.rpow_mul hu,
      ← Real.rpow_mul hv]
    have e2 : (d : ℝ) / (d + 1) * ((d + 1 : ℕ) : ℝ) = d := by push_cast; field_simp
    have e3 : 1 / ((d : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [e2, e3, Real.rpow_natCast, Real.rpow_one]
  have e4 : ((d : ℝ) / (d + 1) * u + 1 / (d + 1) * v) ^ (d + 1) =
      (d * u + v) ^ (d + 1) / ((d : ℝ) + 1) ^ (d + 1) := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [e1, e4, le_div_iff₀ (by positivity)] at h2
  linarith

theorem one_direction_bound (d : ℕ) (hd : 1 ≤ d) {z a q ρ θ : ℝ} (hq : 0 < q)
    (hρ : 0 ≤ ρ) (hza : z ^ 2 + a ^ 2 ≤ ρ ^ 2) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    z * (sin θ ^ d / d) + (a - q) * sinPowIntegral d θ ≤
      (d : ℝ) ^ d * sinPowIntegral d π / ((d : ℝ) + 1) ^ (d + 1) * ρ ^ (d + 1) / q ^ d := by
  set A := sin θ ^ d / d
  set B := sinPowIntegral d θ
  set Bs := sinPowIntegral d π
  have hB : 0 ≤ B := sinPowIntegral_nonneg d h0 h1
  have hBs : 0 < Bs := sinPowIntegral_pos d pi_pos le_rfl
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hR : 0 ≤ (d : ℝ) ^ d * Bs / ((d : ℝ) + 1) ^ (d + 1) * ρ ^ (d + 1) / q ^ d :=
    div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hBs.le) (by positivity))
      (pow_nonneg hρ _)) (pow_nonneg hq.le _)
  have e7 : z * A + (a - q) * B = (z * A + a * B) - q * B := by ring
  rw [e7]
  set Y := z * A + a * B
  rcases le_or_gt Y (q * B) with hY | hY
  · linarith
  have hY0 : 0 ≤ Y := (mul_nonneg hq.le hB).trans hY.le
  have hCS : Y ^ 2 ≤ ρ ^ 2 * (A ^ 2 + B ^ 2) := by
    have : Y ^ 2 ≤ (z ^ 2 + a ^ 2) * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (z * B - a * A)]
    exact this.trans (mul_le_mul_of_nonneg_right hza (by positivity))
  have hA := sq_add_sq_pow_le d hd h0 h1
  have h2 : (Y ^ (d + 1)) ^ 2 ≤ (ρ ^ (d + 1) * Bs * B ^ d) ^ 2 := by
    calc (Y ^ (d + 1)) ^ 2 = (Y ^ 2) ^ (d + 1) := pow_right_comm _ _ _
      _ ≤ (ρ ^ 2 * (A ^ 2 + B ^ 2)) ^ (d + 1) := pow_le_pow_left₀ (sq_nonneg _) hCS _
      _ = (ρ ^ 2) ^ (d + 1) * (A ^ 2 + B ^ 2) ^ (d + 1) := mul_pow _ _ _
      _ ≤ (ρ ^ 2) ^ (d + 1) * (Bs ^ 2 * B ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (ρ ^ (d + 1) * Bs * B ^ d) ^ 2 := by ring
  have h3 : Y ^ (d + 1) ≤ ρ ^ (d + 1) * Bs * B ^ d :=
    (pow_le_pow_iff_left₀ (pow_nonneg hY0 _)
      (mul_nonneg (mul_nonneg (pow_nonneg hρ _) hBs.le) (pow_nonneg hB _)) two_ne_zero).1 h2
  set T := q * B + (d : ℝ) ^ d * Bs / ((d : ℝ) + 1) ^ (d + 1) * ρ ^ (d + 1) / q ^ d
  have h4 : ρ ^ (d + 1) * Bs * B ^ d ≤ T ^ (d + 1) := by
    have h5 := pow_succ_le_add_pow d (u := q * B / d)
      (v := (d : ℝ) ^ d * Bs / ((d : ℝ) + 1) ^ (d + 1) * ρ ^ (d + 1) / q ^ d)
      (div_nonneg (mul_nonneg hq.le hB) (by positivity)) hR
    have e : (d : ℝ) * (q * B / d) = q * B := by field_simp
    rw [e] at h5
    refine le_trans (le_of_eq ?_) h5
    rw [div_pow, mul_pow]
    field_simp
  have h6 : Y ≤ T := (pow_le_pow_iff_left₀ hY0 (add_nonneg (mul_nonneg hq.le hB) hR)
    (by omega)).1 (h3.trans h4)
  linarith

end B0121
