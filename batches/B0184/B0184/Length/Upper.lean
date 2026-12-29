module

public import B0184.Length.Incident

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem power_bounds (he : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    m * ε * (1 - m * ε) ≤ 1 - (1 - ε) ^ m ∧ 1 - (1 - ε) ^ m ≤ m * ε := by
  have ha := one_add_le_pow_of_two_add_nonneg (a := -ε) (by linarith) m
  rw [← sub_eq_add_neg] at ha
  have hb := one_add_le_pow_of_two_add_nonneg (a := ε) (by linarith) m
  have hc : (1 + ε) ^ m * (1 - ε) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hd := mul_le_mul_of_nonneg_right hb (pow_nonneg (show 0 ≤ 1 - ε by linarith) m)
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (m : ℝ) * ε by positivity)]
  · linarith

theorem upper_algebra (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hr : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    (1 - (1 - ε) ^ m) * (12 + log (16 * (m * ε)) + log (logScale ε) + 2 / logScale ε) +
      m * ε * log (odds ε) + m * ε * log (odds ε) / logScale ε ≤
      m * ε * (log m + log (logScale ε) + 16) := by
  let L := logScale ε
  let r := (m : ℝ) * ε
  have he := h.1
  have hl : 64 ≤ L := h.2.2
  have hl0 : 0 < L := by linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr0 : 0 < r := by unfold r; positivity
  have hb : log (odds ε) ≤ L := (Alphabet.scale_bounds (scale_odds h)).2.1
  have hx : log (16 * (m * ε)) = log 16 + log m - L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hm'.ne' he.ne']
    unfold L logScale
    rw [one_div, Real.log_inv]; ring
  have hs : log (16 : ℝ) ≤ 14 / 5 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have ha : 0 ≤ log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have hc : 0 ≤ log L := Real.log_nonneg (by linarith)
  have hd : 2 / L ≤ 1 / 32 := by rw [div_le_iff₀ hl0]; linarith
  have hu := power_bounds he h.2.1 m
  have hpos : 0 ≤ 1 - (1 - ε) ^ m :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith [h.2.1]) (by linarith))
  have hz : r * log (odds ε) / L ≤ r := by
    rw [div_le_iff₀ hl0]; exact mul_le_mul_of_nonneg_left hb hr0.le
  have hh : r * L ≤ 1 / 64 := (small_product h hr).2
  rw [hx]
  change (1 - (1 - ε) ^ m) * (12 + (log 16 + log m - L) + log L + 2 / L) +
    r * log (odds ε) + r * log (odds ε) / L ≤ r * (log m + log L + 16)
  have hu' : 1 - (1 - ε) ^ m ≤ r := hu.2
  have hl' : r * (1 - r) ≤ 1 - (1 - ε) ^ m := hu.1
  linarith only [hr0, hz, mul_le_mul_of_nonneg_left hb hr0.le,
    mul_le_mul_of_nonneg_left hh hr0.le, mul_le_mul_of_nonneg_right hl' hl0.le,
    mul_le_mul_of_nonneg_left hs hpos, mul_le_mul_of_nonneg_left hd hpos,
    mul_le_mul_of_nonneg_right hu' ha, mul_le_mul_of_nonneg_right hu' hc, hu']

theorem short_upper (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hr : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    erasureDeficit ε m / ε ≤ log m + log (logScale ε) + 16 := by
  have he := h.1
  have h1 := h.2.1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs := (small_product h hr).1
  have hp := isLaw_power (isLaw_flipped he h1) m
  let Q := power (flippedErasure ε) m
  have hu : M Q - m * ε * (log m + log (logScale ε) + 16) ≤ T Q := by
    have := nonempty_extension hp
    apply le_T
    intro r
    have hd : 0 < (1 - ε) / 2 := by linarith
    have hr' := average_incident_bound r hp (pow_pos hd m) (power_diagonal ε)
      (by positivity : 0 < 16 * (m * ε)) (by linarith)
      (by linarith [h.2.2] : 0 < logScale ε) (incident_small he h1 hs)
    rw [power_relative he h1, off_mass he h1, Extension.ingletonDeficit,
      r.mutualInfo_source hp] at hr'
    exact sub_le_comm.mpr (hr'.trans (upper_algebra h hm hr))
  let e : Bits m ≃ Bits m :=
    ⟨complement, complement, fun x => by ext; simp [complement],
      fun x => by ext; simp [complement]⟩
  have eq : ∀ z, Q z = power (erasure ε) m ((Equiv.refl _).symm z.1, e.symm z.2) :=
    fun z => rfl
  have hP := isLaw_erasure he.le h1.le
  rw [M_congr _ _ eq (isLaw_power hP m), T_congr _ _ eq, M_power hP] at hu
  rw [div_le_iff₀ he, erasureDeficit, deficitRate, rate, sub_le_comm, le_div_iff₀ hm']
  linarith

end Length

end B0184
