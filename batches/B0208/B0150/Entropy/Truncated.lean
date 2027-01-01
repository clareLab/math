module

public import B0077.ProductBasis.Entropy

@[expose] public section

namespace B0150

open Real B0077

theorem binEntropy_le_mul_one_sub_log {α : ℝ} (h1 : α < 1) :
    binEntropy α ≤ α * (1 - log α) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hb : 0 < 1 - α := by linarith
  have hlog : log (1 / (1 - α)) ≤ 1 / (1 - α) - 1 := log_le_sub_one_of_pos (by positivity)
  rw [one_div, log_inv] at hlog
  have h2 : -log (1 - α) * (1 - α) ≤ ((1 - α)⁻¹ - 1) * (1 - α) :=
    mul_le_mul_of_nonneg_right hlog hb.le
  have h3 : ((1 - α)⁻¹ - 1) * (1 - α) = α := by
    rw [sub_mul, inv_mul_cancel₀ hb.ne', one_mul]
    ring
  simp only [negMulLog]
  nlinarith

theorem truncatedQaryEntropy_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    truncatedQaryEntropy d x ≤ x * (1 + 4 * log d + log (2 + 1 / x)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ log d := log_nonneg (by linarith)
  have hlog2 : log 2 ≤ log d := log_le_log (by norm_num) hd'
  have hlogd1 : log ((d : ℝ) - 1) ≤ log d := log_le_log (by linarith) (by linarith)
  have hlogd1' : 0 ≤ log ((d : ℝ) - 1) := log_nonneg (by linarith)
  have hcast : (((d : ℤ) - 1 : ℤ) : ℝ) = (d : ℝ) - 1 := by push_cast; ring
  have hx' : 0 < 1 / x := by positivity
  have hL : 0 ≤ log (2 + 1 / x) := log_nonneg (by linarith)
  unfold truncatedQaryEntropy
  rcases le_or_gt x (1 - 1 / (d : ℝ)) with hle | hlt
  · rw [min_eq_right hle, qaryEntropy_eq, hcast]
    have hd0 : 0 < 1 / (d : ℝ) := by positivity
    have hx1 : x < 1 := by linarith
    have h1 := binEntropy_le_mul_one_sub_log hx1
    have h2 : -log x ≤ log (2 + 1 / x) := by
      rw [← log_inv, ← one_div]
      exact log_le_log hx' (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlogd1 hx.le, mul_le_mul_of_nonneg_left h2 hx.le,
      mul_nonneg hx.le hlogd, mul_nonneg hx.le hL]
  · rw [min_eq_left hlt.le, qaryEntropy_eq, hcast]
    have hα0 : 0 ≤ 1 - 1 / (d : ℝ) := (one_sub_inv_mem_Icc hd).1
    have hα1 : 1 - 1 / (d : ℝ) ≤ 1 := (one_sub_inv_mem_Icc hd).2
    have hαh : 1 / 2 ≤ 1 - 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd'
      linarith
    have h1 : (1 - 1 / (d : ℝ)) * log ((d : ℝ) - 1) ≤ log d :=
      (mul_le_of_le_one_left hlogd1' hα1).trans hlogd1
    have h2 : binEntropy (1 - 1 / (d : ℝ)) ≤ log 2 := binEntropy_le_log_two
    have hx2 : 1 / 2 ≤ x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) hlogd, mul_nonneg hx.le (add_nonneg zero_le_one hL)]

theorem mul_truncatedQaryEntropy_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    (n : ℝ) * truncatedQaryEntropy (q * q) (500 * (312 * E) / n) ≤
      156000 * (1 + (1 + 8 * log q) / log 2) * (E * log (2 + n / E)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hd : 2 ≤ q * q := by nlinarith
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlq : 0 ≤ log q := log_nonneg (by linarith)
  have h18 : 0 ≤ 1 + 8 * log q := by positivity
  have hnE : 0 ≤ (n : ℝ) / E := div_nonneg (Nat.cast_nonneg n) hE
  have hL2 : log 2 ≤ log (2 + n / E) := log_le_log (by norm_num) (by linarith)
  have hR : 0 ≤ 156000 * (1 + (1 + 8 * log q) / log 2) * (E * log (2 + n / E)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [div_nonneg h18 hl2.le]))
      (mul_nonneg hE (hl2.le.trans hL2))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact (le_of_eq (by simp)).trans hR
  rcases hE.eq_or_lt with hE0 | hE0
  · rw [← hE0, mul_zero, mul_zero, zero_div, truncatedQaryEntropy_zero hd, mul_zero]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x := 500 * (312 * E) / n with hx
  have hxpos : 0 < x := div_pos (by linarith) hn'
  have hnx' : (n : ℝ) * x = 500 * (312 * E) := by
    rw [hx]
    field_simp
  have hnx : (n : ℝ) * x = 156000 * E := by
    rw [hnx']
    ring
  have hlogqq : log ((q * q : ℕ) : ℝ) = 2 * log q := by
    push_cast
    rw [log_mul hq0 hq0]
    ring
  have h1x : log (2 + 1 / x) ≤ log (2 + n / E) := by
    have h1 : 1 / x ≤ n / E := by
      rw [hx, one_div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hE0 (by linarith)
    exact log_le_log (by positivity) (by linarith)
  have hk : 1 + 8 * log q ≤ (1 + 8 * log q) / log 2 * log (2 + n / E) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL2 h18
  calc (n : ℝ) * truncatedQaryEntropy (q * q) x
      ≤ n * (x * (1 + 4 * log ((q * q : ℕ) : ℝ) + log (2 + 1 / x))) :=
        mul_le_mul_of_nonneg_left (truncatedQaryEntropy_le hd hxpos) hn'.le
    _ = 156000 * E * (1 + 8 * log q + log (2 + 1 / x)) := by
        rw [← mul_assoc, hnx, hlogqq]
        ring
    _ ≤ 156000 * E * ((1 + 8 * log q) / log 2 * log (2 + n / E) + log (2 + n / E)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hE)
    _ = 156000 * (1 + (1 + 8 * log q) / log 2) * (E * log (2 + n / E)) := by ring

end B0150
