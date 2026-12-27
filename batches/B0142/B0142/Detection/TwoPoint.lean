module

public import B0142.Detection.Monotone
public import B0142.Detection.Roots
public import B0142.OneDim.NormalInverse

@[expose] public section

namespace B0142

open MeasureTheory Real Set Filter Topology

theorem normalCDF_add_sub_sub_le {b : ℝ} (hb : 0 ≤ b) (m : ℝ) :
    normalCDF (m + b) - normalCDF (m - b) ≤ 2 * normalCDF b - 1 := by
  have hanti : AntitoneOn (fun m ↦ normalCDF (m + b) - normalCDF (m - b)) (Ici 0) := by
    have hd : ∀ m, HasDerivAt (fun m ↦ normalCDF (m + b) - normalCDF (m - b))
        (normalPDF (m + b) - normalPDF (m - b)) m := fun m ↦
      ((hasDerivAt_normalCDF (m + b)).comp_add_const m b).sub
        ((hasDerivAt_normalCDF (m - b)).comp_sub_const m b)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun m _ ↦ (hd m).continuousAt.continuousWithinAt)
      (fun m _ ↦ (hd m).differentiableAt.differentiableWithinAt) fun m hm ↦ ?_
    rw [interior_Ici] at hm
    rw [(hd m).deriv]
    have : |m - b| ≤ m + b := abs_le.2 ⟨by linarith [hm.out], by linarith⟩
    linarith [normalPDF_le_of_abs_le this]
  have h0 : normalCDF (0 + b) - normalCDF (0 - b) = 2 * normalCDF b - 1 := by
    rw [zero_add, zero_sub, normalCDF_neg]
    ring
  rcases le_total 0 m with hm | hm
  · rw [← h0]
    exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hm) hm
  · have hm' : 0 ≤ -m := by linarith
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hm') hm'
    simp only at this
    rw [h0] at this
    have e1 : normalCDF (m + b) = 1 - normalCDF (-m - b) := by
      rw [← normalCDF_neg]; ring_nf
    have e2 : normalCDF (m - b) = 1 - normalCDF (-m + b) := by
      rw [← normalCDF_neg]; ring_nf
    rw [e1, e2]
    linarith

theorem mixtureDistance_neg (a h : ℝ) : mixtureDistance a (-h) = mixtureDistance a h := by
  rw [mixtureDistance_eq_integral_max, mixtureDistance_eq_integral_max,
    ← integral_neg_eq_self (fun x ↦ max (normalPDF x * (1 - mixtureDensity a h x)) 0)]
  congr 1
  ext x
  rw [normalPDF_neg, mixtureDensity_neg]

theorem minimalMixtureDistance_le_abs {a h : ℝ} (hh : |h| ≤ a) :
    minimalMixtureDistance a ≤ mixtureDistance a h := by
  rcases le_total 0 h with h0 | h0
  · exact minimalMixtureDistance_le ⟨h0, (le_abs_self h).trans hh⟩
  · rw [← mixtureDistance_neg]
    exact minimalMixtureDistance_le ⟨by linarith, (neg_le_abs h).trans hh⟩

theorem le_of_forall_cdfDifference_sub_le_left {b h c D : ℝ}
    (hW : ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D) :
    cdfDifference b h c ≤ D := by
  have ht := tendsto_cdfDifference_atBot b h
  have hl : Tendsto (fun s ↦ cdfDifference b h c - cdfDifference b h s) atBot
      (𝓝 (cdfDifference b h c - 0)) := tendsto_const_nhds.sub ht
  rw [sub_zero] at hl
  exact le_of_tendsto hl ((eventually_le_atBot c).mono fun s hs ↦ hW s c hs le_rfl)

theorem le_of_forall_cdfDifference_sub_le_right {b h c D : ℝ}
    (hW : ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D) :
    -cdfDifference b h c ≤ D := by
  have ht := tendsto_cdfDifference_atTop b h
  have hl : Tendsto (fun t ↦ cdfDifference b h t - cdfDifference b h c) atTop
      (𝓝 (0 - cdfDifference b h c)) := ht.sub tendsto_const_nhds
  rw [zero_sub] at hl
  exact le_of_tendsto hl ((eventually_ge_atTop c).mono fun t ht ↦ hW c t le_rfl ht)

theorem two_point_of_outside {a b h c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : |h| ≤ b)
    (he : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b))
    (hW : ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D)
    (hout : |h| < b → c < negativeRoot b h ∨ positiveRoot b h < c →
      minimalMixtureDistance a ≤ D) :
    minimalMixtureDistance a ≤ D := by
  have hmax := normalCDF_add_sub_sub_le hb.le (c - h)
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := strictMono_normalCDF hlt
    linarith
  have hhalf : minimalMixtureDistance a ≤
      (normalCDF (c - h + b) - normalCDF (c - h - b)) / 2 := by
    have := minimalMixtureDistance_le_normalCDF ha
    linarith
  rcases lt_or_eq_of_le hh with hlt | heq
  · by_cases hin : negativeRoot b h ≤ c ∧ c ≤ positiveRoot b h
    · have hD := hW _ _ hin.1 hin.2
      rw [← mixtureDistance_eq_cdfDifference_roots hb hlt] at hD
      exact ((minimalMixtureDistance_mono ha hab).trans
        (minimalMixtureDistance_le_abs hh)).trans hD
    · rw [not_and_or, not_le, not_le] at hin
      exact hout hlt hin
  · rcases abs_eq hb.le |>.1 heq with hpos | hneg
    · have hl := le_of_forall_cdfDifference_sub_le_left hW
      have e : cdfDifference b h c = (normalCDF (c - h + b) - normalCDF (c - h - b)) / 2 := by
        unfold cdfDifference
        rw [hpos]
        ring_nf
      linarith
    · have hl := le_of_forall_cdfDifference_sub_le_right hW
      have e : -cdfDifference b h c =
          (normalCDF (c - h + b) - normalCDF (c - h - b)) / 2 := by
        unfold cdfDifference
        rw [hneg]
        ring_nf
      linarith

end B0142
