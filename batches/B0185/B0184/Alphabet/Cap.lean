module

public import B0184.Alphabet.Scale

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Alphabet

variable {j k : ℕ} {ε : ℝ}

def values (ε : ℝ) (j k : ℕ) := {v : ℝ | ∃ r : Extension (erasure ε),
  WithinCap j r.cardC ∧ WithinCap k r.cardD ∧ r.ingletonDeficit = v}

theorem values_bounded (he : 0 < ε) (h1 : ε < 1) (j k : ℕ) : BddAbove (values ε j k) := by
  refine ⟨erasureDeficit ε 1, ?_⟩
  rintro _ ⟨r, _, _, rfl⟩
  exact deficit_le_one he h1 r

theorem values_nonempty (he : 0 < ε) (h1 : ε < 1) (hj : AdmissibleCap j)
    (hk : AdmissibleCap k) : (values ε j k).Nonempty := by
  obtain ⟨r, hc, hd, hr⟩ := exists_zero he h1
  exact ⟨0, r, hj.imp_right hc.trans, hk.imp_right hd.trans, hr⟩

theorem capped_lower (h : OddsAtLeastSixteen ε) (hj : AdmissibleCap j)
    (hk : AdmissibleCap k) :
    log (capMin j (capMin k (log (odds ε)))) - 14 ≤ cappedDeficit ε j k / ε := by
  have ha := (scale_bounds h).1
  obtain ⟨hk2, hka, hkk⟩ := capMin_bounds hk ha
  obtain ⟨hj2, hjk, hjj⟩ := capMin_bounds hj hk2
  obtain ⟨r, hc, hd, hr⟩ := exists_lower h hj2 (hjk.trans hka)
  have hc' : WithinCap j r.cardC := hjj.imp_right fun h' => Nat.cast_le.mp (hc.trans h')
  have hd' : WithinCap k r.cardD := hkk.imp_right fun h' =>
    Nat.cast_le.mp (hd.trans (hjk.trans h'))
  exact hr.trans (div_le_div_of_nonneg_right
    (le_csSup (values_bounded h.1 h.2.1 j k) ⟨r, hc', hd', rfl⟩) h.1.le)

theorem capped_upper (h : OddsAtLeastSixteen ε) (hj : AdmissibleCap j)
    (hk : AdmissibleCap k) :
    cappedDeficit ε j k / ε ≤ log (capMin j (capMin k (log (odds ε)))) + 14 := by
  obtain ⟨ha, _, hL⟩ := scale_bounds h
  have he := h.1
  have h1 := h.2.1
  have h0 := h.2.2
  rw [div_le_iff₀ he]
  apply csSup_le (values_nonempty h.1 h.2.1 hj hk)
  rintro _ ⟨r, hc, hd, rfl⟩
  rw [← div_le_iff₀ he]
  obtain ⟨hi, hl⟩ := erasure_record_bounds he h1 r
  have hi' := condInfoAt_le_log r (e := (false, false)) he
  have hp : ∀ F : r.Ω → ℕ, (0 : ℝ) < supportCard r.μ F := by
    intro F
    obtain ⟨i, hpos⟩ := exists_pos_of_isLaw r.isLaw
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨F i, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, hpos⟩, rfl⟩⟩)
  have hmin : (0 : ℝ) < min (r.cardC : ℝ) r.cardD := lt_min (hp r.C) (hp r.D)
  have hs : ∀ x : ℝ, min (r.cardC : ℝ) r.cardD ≤ x →
      r.ingletonDeficit / ε ≤ log x + 14 := by
    intro x hx
    linarith [Real.log_le_log hmin hx]
  have hb : r.ingletonDeficit / ε ≤ log (log (odds ε)) + 14 := by
    have := (scale_bounds h).2.1
    have hpos : 0 < odds ε := by linarith
    have hu := Real.log_le_log (one_div_pos.mpr he) (show 1 / ε ≤ 4 * odds ε by
      have : 1 / ε = 2 * odds ε + 1 := by unfold odds; field_simp; ring
      linarith)
    rw [Real.log_mul (by norm_num) hpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat] at hu
    have hv := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h0
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat] at hv
    have hh := Real.log_le_log (show 0 < 1 + logScale ε by linarith)
      (show 1 + logScale ε ≤ 2 * log (odds ε) by
        unfold logScale; linarith [Real.log_two_gt_d9])
    rw [Real.log_mul (by norm_num) (by linarith)] at hh
    linarith [Real.log_two_lt_d9]
  have step : ∀ (n : ℕ) (u : ℝ), (n ≠ 0 → min (r.cardC : ℝ) r.cardD ≤ n) →
      r.ingletonDeficit / ε ≤ log u + 14 →
      r.ingletonDeficit / ε ≤ log (capMin n u) + 14 := by
    intro n u hn hu
    unfold capMin
    split_ifs with hz
    · exact hu
    rcases min_choice (n : ℝ) u with e | e <;> rw [e]
    · exact hs _ (hn hz)
    · exact hu
  exact step j _ (fun hz => min_le_of_left_le (Nat.cast_le.mpr (hc.resolve_left hz)))
    (step k _ (fun hz => min_le_of_right_le (Nat.cast_le.mpr (hd.resolve_left hz))) hb)

theorem uncapped (he : 0 < ε) (h1 : ε < 1) :
    cappedDeficit ε 0 0 = erasureDeficit ε 1 := by
  have hP := isLaw_erasure he.le h1.le
  apply le_antisymm
  · apply csSup_le (values_nonempty he h1 (Or.inl rfl) (Or.inl rfl))
    rintro _ ⟨r, _, _, rfl⟩
    exact deficit_le_one he h1 r
  · rw [erasureDeficit_one, sub_le_comm]
    have := nonempty_extension hP
    apply le_T
    intro r
    have hr := le_csSup (values_bounded he h1 0 0)
      (show r.ingletonDeficit ∈ values ε 0 0 from ⟨r, Or.inl rfl, Or.inl rfl, rfl⟩)
    rw [Extension.ingletonDeficit, r.mutualInfo_source hP] at hr
    exact sub_le_comm.mp hr

end Alphabet

end B0184
