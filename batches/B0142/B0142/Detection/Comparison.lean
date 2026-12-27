module

public import B0142.Detection.TwoGaussian
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set

theorem gaussianReal_Ioi_pos (c : ℝ) : 0 < gaussianReal 0 1 (Ioi c) := by
  have h := gaussianReal_real_Ioi 0 c
  rw [compl_Iic, sub_zero] at h
  have hpos : 0 < (gaussianReal 0 1).real (Ioi c) := by
    rw [h]
    linarith [normalCDF_lt_one c]
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

theorem gaussianReal_Iic_pos (c : ℝ) : 0 < gaussianReal 0 1 (Iic c) := by
  have h := gaussianReal_real_Iic 0 c
  rw [sub_zero] at h
  have hpos : 0 < (gaussianReal 0 1).real (Iic c) := by
    rw [h]
    exact normalCDF_pos c
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

theorem setIntegral_pos_of_pos {D : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hD : IntegrableOn D s (gaussianReal 0 1)) (hpos : ∀ x ∈ s, 0 < D x)
    (hμ : 0 < gaussianReal 0 1 s) : 0 < ∫ x in s, D x ∂gaussianReal 0 1 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem hs).mono fun x hx ↦
    (hpos x hx).le) hD]
  have : Function.support D ∩ s = s := by
    ext x
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos x h).ne', h⟩⟩
  rwa [this]

theorem pos_right_of_convexOn {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ univ ψ) {x₀ x₁ y : ℝ}
    (h01 : x₀ < x₁) (h1y : x₁ < y) (h0 : ψ x₀ < 0) (h1 : 0 < ψ x₁) : 0 < ψ y := by
  have := hψ.lt_right_of_left_lt (mem_univ x₀) (mem_univ y)
    (by rw [openSegment_eq_Ioo (h01.trans h1y)]; exact ⟨h01, h1y⟩) (h0.trans h1)
  linarith

theorem pos_left_of_convexOn {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ univ ψ) {x₀ x₁ y : ℝ}
    (h10 : x₁ < x₀) (hy1 : y < x₁) (h0 : ψ x₀ < 0) (h1 : 0 < ψ x₁) : 0 < ψ y := by
  have := hψ.lt_left_of_right_lt (mem_univ y) (mem_univ x₀)
    (by rw [openSegment_eq_Ioo (hy1.trans h10)]; exact ⟨hy1, h10⟩) (h0.trans h1)
  linarith

theorem setIntegral_Icc_sub_nonpos {D ψ : ℝ → ℝ} {c s t : ℝ} (hψ : ConvexOn ℝ univ ψ)
    (hneg : ∀ x, D x < 0 ↔ ψ x < 0) (hpos : ∀ x, 0 < D x ↔ 0 < ψ x)
    (hD : Integrable D (gaussianReal 0 1))
    (hl : ∫ x in Iic c, D x ∂gaussianReal 0 1 = 0) (hr : ∫ x in Ioi c, D x ∂gaussianReal 0 1 = 0)
    (hsc : s ≤ c) (hct : c ≤ t) : ∫ x in Icc s t, D x ∂gaussianReal 0 1 ≤ 0 := by
  have hleft : ∫ x in Icc s c, D x ∂gaussianReal 0 1 ≤ 0 := by
    by_cases hall : ∀ x < s, 0 ≤ D x
    · have hu : Iic c = Iio s ∪ Icc s c := by
        ext x
        simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
        constructor
        · intro hx
          by_cases hxs : x < s
          · exact Or.inl hxs
          · exact Or.inr ⟨not_lt.1 hxs, hx⟩
        · rintro (hx | hx)
          · exact le_of_lt (hx.trans_le hsc)
          · exact hx.2
      have hdis : Disjoint (Iio s) (Icc s c) :=
        Set.disjoint_left.2 fun x hx hx' ↦ absurd hx'.1 (not_le.2 hx)
      have hsplit := setIntegral_union (μ := gaussianReal 0 1) (f := D)
        hdis
        measurableSet_Icc hD.integrableOn hD.integrableOn
      rw [← hu, hl] at hsplit
      have h0 : 0 ≤ ∫ x in Iio s, D x ∂gaussianReal 0 1 :=
        setIntegral_nonneg measurableSet_Iio fun x hx ↦ hall x hx
      linarith
    · push Not at hall
      obtain ⟨x₀, hx₀, hD₀⟩ := hall
      refine setIntegral_nonpos measurableSet_Icc fun x hx ↦ ?_
      by_contra hx1
      push Not at hx1
      have hψ₁ := (hpos x).1 hx1
      have hψ₀ := (hneg x₀).1 hD₀
      have hgt : 0 < ∫ y in Ioi c, D y ∂gaussianReal 0 1 :=
        setIntegral_pos_of_pos measurableSet_Ioi hD.integrableOn (fun y hy ↦ (hpos y).2
          (pos_right_of_convexOn hψ (hx₀.trans_le hx.1) (hx.2.trans_lt hy) hψ₀ hψ₁))
          (gaussianReal_Ioi_pos c)
      linarith
  have hright : ∫ x in Ioc c t, D x ∂gaussianReal 0 1 ≤ 0 := by
    by_cases hall : ∀ x, t < x → 0 ≤ D x
    · have hu : Ioi c = Ioc c t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi hct).symm
      have hsplit := setIntegral_union (μ := gaussianReal 0 1) (f := D)
        (Ioc_disjoint_Ioi_same (a := c) (b := t)) measurableSet_Ioi hD.integrableOn hD.integrableOn
      rw [← hu, hr] at hsplit
      have h0 : 0 ≤ ∫ x in Ioi t, D x ∂gaussianReal 0 1 :=
        setIntegral_nonneg measurableSet_Ioi fun x hx ↦ hall x hx
      linarith
    · push Not at hall
      obtain ⟨x₀, hx₀, hD₀⟩ := hall
      refine setIntegral_nonpos measurableSet_Ioc fun x hx ↦ ?_
      by_contra hx1
      push Not at hx1
      have hψ₁ := (hpos x).1 hx1
      have hψ₀ := (hneg x₀).1 hD₀
      have hgt : 0 < ∫ y in Iic c, D y ∂gaussianReal 0 1 :=
        setIntegral_pos_of_pos measurableSet_Iic hD.integrableOn (fun y hy ↦ (hpos y).2
          (pos_left_of_convexOn hψ (hx.2.trans_lt hx₀) (lt_of_le_of_lt hy hx.1) hψ₀ hψ₁))
          (gaussianReal_Iic_pos c)
      linarith
  have hu : Icc s t = Icc s c ∪ Ioc c t := (Icc_union_Ioc_eq_Icc hsc hct).symm
  have hdis2 : Disjoint (Icc s c) (Ioc c t) :=
    Set.disjoint_left.2 fun x hx hx' ↦ absurd hx.2 (not_le.2 hx'.1)
  rw [hu, setIntegral_union hdis2
    measurableSet_Ioc hD.integrableOn
    hD.integrableOn]
  linarith

end B0142
