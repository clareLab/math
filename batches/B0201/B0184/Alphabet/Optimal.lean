module

public import B0184.Alphabet.Cap

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {j k : ℕ} {ε : ℝ}

theorem scale_log_bounds (h : OddsAtLeastSixteen ε) :
    log (log (odds ε)) ≤ log (logScale ε) ∧ log (logScale ε) ≤ log (log (odds ε)) + 1 := by
  obtain ⟨ha, haL, hL⟩ := scale_bounds h
  have ha0 : 0 < log (odds ε) := by linarith
  refine ⟨Real.log_le_log ha0 haL, ?_⟩
  have hh := Real.log_le_log (ha0.trans_le haL) hL
  rw [Real.log_mul (by norm_num) ha0.ne'] at hh
  linarith [Real.log_two_lt_d9]

theorem single_bounds (h : OddsAtLeastSixteen ε) :
    |erasureDeficit ε 1 / ε - log (logScale ε)| ≤ 15 := by
  have ha : AdmissibleCap 0 := Or.inl rfl
  have hl := capped_lower h ha ha
  have hu := capped_upper h ha ha
  simp only [uncapped h.1 h.2.1, capMin, ite_true] at hl hu
  obtain ⟨h1, h2⟩ := scale_log_bounds h
  rw [abs_le]
  constructor <;> linarith

theorem near_optimal (h : OddsAtLeastSixteen ε) (B : ℝ)
    (r : Extension (erasure ε)) (hr : erasureDeficit ε 1 - B * ε ≤ r.ingletonDeficit) :
    log (logScale ε) - 24 - B ≤ r.condInfoAt (false, false) ∧
    r.condInfoAt (false, false) ≤ log (min r.cardC r.cardD : ℝ) ∧
    exp (-24 - B) * logScale ε ≤ (min r.cardC r.cardD : ℝ) := by
  have he := h.1
  have h1 := (erasure_record_bounds he h.2.1 r).1
  have h2 := (abs_le.mp (single_bounds h)).1
  have hh := div_le_div_of_nonneg_right hr he.le
  rw [sub_div, mul_div_cancel_right₀ _ he.ne'] at hh
  have hl : log (logScale ε) - 24 - B ≤ r.condInfoAt (false, false) := by linarith
  have hb := condInfoAt_le_log r (e := (false, false)) he
  refine ⟨hl, hb, ?_⟩
  obtain ⟨ha, haL, _⟩ := scale_bounds h
  have hL : 0 < logScale ε := by linarith
  have hm : (0 : ℝ) < min (r.cardC : ℝ) r.cardD := by
    obtain ⟨i, hi⟩ := exists_pos_of_isLaw r.isLaw
    have hc : ∀ F : r.Ω → ℕ, (0 : ℝ) < supportCard r.μ F := fun F =>
      Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩)
    exact lt_min (hc _) (hc _)
  rw [← Real.log_le_log_iff (by positivity) hm, Real.log_mul (by positivity) hL.ne',
    Real.log_exp]
  linarith

theorem exists_near_optimal (h : OddsAtLeastSixteen ε) :
    ∃ r : Extension (erasure ε), (r.cardC : ℝ) ≤ log (odds ε) ∧
      (r.cardD : ℝ) ≤ log (odds ε) ∧ erasureDeficit ε 1 - 28 * ε ≤ r.ingletonDeficit := by
  obtain ⟨ha, haL, _⟩ := scale_bounds h
  obtain ⟨r, hc, hd, hr⟩ := exists_lower h ha le_rfl
  refine ⟨r, hc, hd, ?_⟩
  have he := h.1
  rw [← div_le_div_iff_of_pos_right he, sub_div, mul_div_cancel_right₀ _ he.ne']
  have hu := capped_upper h (Or.inl rfl) (Or.inl rfl)
  simp only [uncapped he h.2.1, capMin, ite_true] at hu
  linarith [(abs_le.mp (single_bounds h)).2, (scale_log_bounds h).2]

end Alphabet

end B0184
