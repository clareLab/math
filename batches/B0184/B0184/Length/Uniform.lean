module

public import B0184.Length.Choice

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem concatenate (he : 0 < ε) (h1 : ε < 1) (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    ((m / k : ℕ) : ℝ) * k * (erasureDeficit ε k / ε) ≤ m * (erasureDeficit ε m / ε) := by
  let n := m / k
  let t := m % k
  have heq : t + n * k = m := (Nat.mod_add_div' _ _)
  have ht := T_power_add (isLaw_erasure he.le h1.le) t (n * k)
  rw [heq] at ht
  have hu : T (power (erasure ε) t) ≤ t * M (erasure ε) := by
    have hu := T_repeat he h1 1 t
    rw [Nat.mul_one, T_power_one] at hu
    have hv := deficit_nonneg he h1
    rw [erasureDeficit_one, sub_nonneg] at hv
    exact hu.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  have eq : (t : ℝ) + n * k = m := by exact_mod_cast heq
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  change (n : ℝ) * k * _ ≤ _
  simp only [erasureDeficit, deficitRate, rate]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right he,
    mul_sub, mul_sub, mul_assoc (n : ℝ) (k : ℝ) (_ / _), mul_div_cancel₀ _ hm'.ne',
    mul_div_cancel₀ _ hk'.ne']
  linarith only [ht, T_repeat he h1 k n, hu, congrArg (fun z => z * M (erasure ε)) eq]

theorem long_lower (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hr : 1 / logScale ε ^ 2 < (m : ℝ) * ε) :
    logScale ε - 49 * √(logScale ε) ≤ erasureDeficit ε m / ε := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_length h
  let L := logScale ε
  have hl : 64 ≤ L := h.2.2
  have hL : 0 < L := by linarith
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu : 0 ≤ log L := Real.log_nonneg (by linarith)
  have hv : L - 2 * log L < log m := lt_of_not_ge (fun e => hr.not_ge ((short_iff h hm).mpr e))
  have hk2' : log k ≤ L - 3 * log L := hk2
  have hkm : (k : ℝ) * L ≤ m := by
    rw [← Real.log_le_log_iff (by positivity) hm', Real.log_mul hk'.ne' hL.ne']
    linarith
  have hs := short_sqrt h hk ((short_iff h hk).mpr (show log k ≤ L - 2 * log L by linarith))
  have ht : L - 48 * √L ≤ erasureDeficit ε k / ε := by
    unfold L; linarith
  let a := ((m / k : ℕ) : ℝ) * k
  have ha : a ≤ m := by unfold a; exact_mod_cast Nat.div_mul_le_self m k
  have ha' : (m : ℝ) ≤ a + k := by
    have he : m % k + m / k * k = m := Nat.mod_add_div' _ _
    unfold a
    exact_mod_cast (show m ≤ m / k * k + k by have := Nat.mod_lt m hk; omega)
  have hc : a * (L - 48 * √L) ≤ m * (erasureDeficit ε m / ε) :=
    (mul_le_mul_of_nonneg_left ht (by unfold a; positivity)).trans (concatenate h.1 h.2.1 hm hk)
  have hs8 : 8 ≤ √L := (scale_sqrt h).1
  change L - 49 * √L ≤ _
  apply le_of_mul_le_mul_left _ hm'
  nlinarith only [hc, hkm, mul_le_mul_of_nonneg_right ha' hL.le,
    mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg L),
    mul_le_mul_of_nonneg_left hs8 hm'.le, hm']

theorem uniform_bound (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m) :
    |erasureDeficit ε m / ε - lengthProfile ε m| ≤ 49 * √(logScale ε) := by
  obtain ⟨hs, hs'⟩ := scale_sqrt h
  have hl := Real.log_nonneg (show 1 ≤ logScale ε by linarith [h.2.2])
  rw [abs_le, lengthProfile]
  rcases le_or_gt ((m : ℝ) * ε) (1 / logScale ε ^ 2) with hr | hr
  · have hh := (short_iff h hm).mp hr
    rw [min_eq_right (by linarith : log m ≤ logScale ε)]
    constructor <;> linarith [short_sqrt h hm hr, short_upper h hm hr]
  · have hh := lt_of_not_ge (fun e => hr.not_ge ((short_iff h hm).mpr e))
    rcases min_choice (logScale ε) (log m) with e | e <;> rw [e] <;> constructor <;>
      linarith [long_lower h hm hr, rate_upper h.1 h.2.1 hm,
        min_le_left (logScale ε) (log m), min_le_right (logScale ε) (log m)]

end Length

end B0184
