module

public import B0142.Detection.OneDim
public import B0142.Detection.Reduction
public import B0142.Detection.TwoPoint

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set

theorem detection_lower_bound_of_outside
    (hout : ∀ a b h c D : ℝ, 0 < a → 0 < b → |h| < b →
      2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b) →
      (∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤ D) →
      (c < negativeRoot b h ∨ positiveRoot b h < c) → minimalMixtureDistance a ≤ D)
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Fin 2} {X G : Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ} (hB : Measurable B)
    (hX : Measurable X) (hG : Measurable G) (h0 : P (B ⁻¹' {0}) = 2⁻¹)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) (ha : 0 < a)
    (hTV : totalVariation ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G)) =
      2 * cdf (gaussianReal 0 1) a - 1) :
    minimalMixtureDistance a ≤
      totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨f, g, hf0, hg0, hfm, hga, hfl, hgl, hfi, hgi, hf1, hg1, hδ, hD⟩ :=
    detection_reduction hB hX hG h0 hGlaw hind hTV
  obtain ⟨b, h, c, hb, hh, he, hW⟩ :=
    detection_one_dim hf0 hg0 hfm hga hfl hgl hfi hgi hf1 hg1
  have hΦ : 0 < 2 * normalCDF a - 1 := by
    have := strictMono_normalCDF ha
    rw [normalCDF_zero] at this
    linarith
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · rw [← hb'] at hh he
      have : h = 0 := abs_nonpos_iff.1 hh
      rw [this] at he
      simp only [add_zero, sub_zero, sub_self] at he
      linarith
  rw [he] at hδ
  exact (two_point_of_outside ha hb0 hh hδ hW fun hlt hc ↦ hout a b h c _ ha hb0 hlt hδ hW hc).trans
    hD

end B0142
