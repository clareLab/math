module

public import B0142.Detection.TwoPoint

@[expose] public section

namespace B0142

open Real Set

theorem cdfDifference_neg (b h x : ℝ) : cdfDifference b h (-x) = -cdfDifference b (-h) x := by
  unfold cdfDifference
  rw [show -x - (h + b) = -(x - (-h - b)) by ring, show -x - (h - b) = -(x - (-h + b)) by ring,
    normalCDF_neg, normalCDF_neg, normalCDF_neg]
  ring

theorem two_point_outside_of_gt_positiveRoot
    (hgt : ∀ a b h c D : ℝ, 0 < a → 0 < b → |h| < b →
      2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b) →
      positiveRoot b h < c →
      cdfDifference b h c - cdfDifference b h (negativeRoot b h) ≤ D →
      minimalMixtureDistance a ≤ D)
    (a b h c D : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : |h| < b)
    (he : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b))
    (hW : ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D)
    (hc : c < negativeRoot b h ∨ positiveRoot b h < c) : minimalMixtureDistance a ≤ D := by
  have hh' : |-h| < b := by rwa [abs_neg]
  obtain ⟨hs, -⟩ := positiveRoot_spec hb hh
  obtain ⟨hr, -⟩ := negativeRoot_spec hb hh
  rcases hc with hc | hc
  · have hn : negativeRoot b h = -positiveRoot b (-h) := rfl
    have hn' : negativeRoot b (-h) = -positiveRoot b h := by
      unfold negativeRoot
      rw [neg_neg]
    refine hgt a b (-h) (-c) D ha hb hh' ?_ (by rw [hn] at hc; linarith) ?_
    · rw [show -c - -h + b = -(c - h - b) by ring, show -c - -h - b = -(c - h + b) by ring,
        normalCDF_neg, normalCDF_neg]
      linarith
    · rw [hn', cdfDifference_neg, cdfDifference_neg, neg_neg]
      have := hW c (positiveRoot b h) le_rfl (by linarith)
      linarith
  · exact hgt a b h c D ha hb hh he hc (hW _ c (by linarith) le_rfl)

end B0142
