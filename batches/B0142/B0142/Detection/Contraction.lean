module

public import B0142.Detection.Distribution
public import B0142.Detection.TwoGaussian
public import Mathlib.MeasureTheory.Group.Convolution

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

theorem map_prod_gaussianReal {θ σ : ℝ} (h : θ ^ 2 + σ ^ 2 = 1) (m : ℝ) :
    ((gaussianReal m 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ θ * p.1 + σ * p.2) =
      gaussianReal (θ * m) 1 := by
  have e1 := gaussianReal_map_const_mul (μ := m) (v := 1) θ
  have e2 := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  have hc := gaussianReal_conv_gaussianReal (m₁ := θ * m) (m₂ := σ * 0)
    (v₁ := .mk (θ ^ 2) (sq_nonneg _) * 1) (v₂ := .mk (σ ^ 2) (sq_nonneg _) * 1)
  rw [← e1, ← e2, Measure.conv, Measure.map_prod_map _ _ (measurable_const_mul θ)
    (measurable_const_mul σ), Measure.map_map (by fun_prop) (by fun_prop)] at hc
  have hm : θ * m + σ * 0 = θ * m := by ring
  have hv : (.mk (θ ^ 2) (sq_nonneg _) * 1 + .mk (σ ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = 1 := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, mul_one]
    exact h
  rw [hm, hv] at hc
  exact hc

theorem integral_normalCDF_affine {θ σ : ℝ} (hσ : 0 < σ) (h : θ ^ 2 + σ ^ 2 = 1) (m t : ℝ) :
    ∫ x, normalCDF ((t - θ * x) / σ) ∂gaussianReal m 1 = normalCDF (t - θ * m) := by
  have hf : Measurable fun p : ℝ × ℝ ↦ θ * p.1 + σ * p.2 := by fun_prop
  have key := congrArg (fun μ : Measure ℝ ↦ μ (Iic t)) (map_prod_gaussianReal h m)
  rw [Measure.map_apply hf measurableSet_Iic, Measure.prod_apply (hf measurableSet_Iic),
    gaussianReal_Iic_shift] at key
  have hset : ∀ x : ℝ, Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ θ * p.1 + σ * p.2) ⁻¹' Iic t) =
      Iic ((t - θ * x) / σ) := by
    intro x
    ext w
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hσ]
    constructor <;> intro hw <;> linarith
  simp_rw [hset, gaussianReal_Iic] at key
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ normalCDF_nonneg _)
    (continuous_normalCDF.comp (by fun_prop)).aestronglyMeasurable, key,
    ENNReal.toReal_ofReal (normalCDF_nonneg _)]

theorem integral_gaussianReal_eq_normalPDF (c : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂gaussianReal c 1 = ∫ y, normalPDF (y - c) * f y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  funext y
  simp [gaussianPDFReal, normalPDF]

theorem integrable_normalPDF_sub_mul (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ y, |f y| ≤ 1) : Integrable fun y ↦ normalPDF (y - c) * f y := by
  refine (integrable_normalPDF.comp_sub_right c).mono'
    ((continuous_normalPDF.comp (continuous_sub_right c)).mul hf).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (normalPDF_pos _)]
  exact mul_le_of_le_one_right (normalPDF_pos _).le (hb y)

theorem cdfDifference_smul (a h θ x : ℝ) : cdfDifference (θ * a) (θ * h) x =
    normalCDF (x - θ * 0) - 2⁻¹ * (normalCDF (x - θ * (h + a)) + normalCDF (x - θ * (h - a))) := by
  simp only [cdfDifference, mul_zero, sub_zero, mul_add, mul_sub]

theorem mixtureDistance_smul_le {a h θ : ℝ} (ha : 0 < a) (hh : |h| < a) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) : mixtureDistance (θ * a) (θ * h) ≤ mixtureDistance a h := by
  have hθa : 0 < θ * a := mul_pos hθ0 ha
  have hθh : |θ * h| < θ * a := by
    rw [abs_mul, abs_of_pos hθ0]
    exact mul_lt_mul_of_pos_left hh hθ0
  obtain ⟨r, s, hr, hs, -, -, hD⟩ := mixtureDistance_eq_roots hθa hθh
  set σ := √(1 - θ ^ 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.2 (by nlinarith)
  have hθσ : θ ^ 2 + σ ^ 2 = 1 := by
    rw [hσdef, sq_sqrt (by nlinarith)]
    ring
  set g : ℝ → ℝ := fun y ↦ normalCDF ((s - θ * y) / σ) - normalCDF ((r - θ * y) / σ) with hg
  have hgc : Continuous g :=
    (continuous_normalCDF.comp (by fun_prop)).sub (continuous_normalCDF.comp (by fun_prop))
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ sub_nonneg.2 (strictMono_normalCDF.monotone
    (div_le_div_of_nonneg_right (by linarith) hσ.le))
  have hg1 : ∀ y, g y ≤ 1 := fun y ↦ by
    have := normalCDF_lt_one ((s - θ * y) / σ)
    have := normalCDF_nonneg ((r - θ * y) / σ)
    simp only [hg]
    linarith
  have hgb : ∀ y, |g y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [hg0 y], hg1 y⟩
  have hdiff : ∀ c : ℝ, normalCDF (s - θ * c) - normalCDF (r - θ * c) =
      ∫ y, normalPDF (y - c) * g y := by
    intro c
    rw [← integral_normalCDF_affine hσ hθσ c s, ← integral_normalCDF_affine hσ hθσ c r,
      integral_gaussianReal_eq_normalPDF, integral_gaussianReal_eq_normalPDF,
      ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [hg]
      ring
    · exact integrable_normalPDF_sub_mul c (continuous_normalCDF.comp (by fun_prop)) fun y ↦ by
        rw [abs_of_nonneg (normalCDF_nonneg _)]
        exact (normalCDF_lt_one _).le
    · exact integrable_normalPDF_sub_mul c (continuous_normalCDF.comp (by fun_prop)) fun y ↦ by
        rw [abs_of_nonneg (normalCDF_nonneg _)]
        exact (normalCDF_lt_one _).le
  have hcomb : cdfDifference (θ * a) (θ * h) s - cdfDifference (θ * a) (θ * h) r =
      ∫ y, normalPDF y * (1 - mixtureDensity a h y) * g y := by
    have i0 := integrable_normalPDF_sub_mul 0 hgc hgb
    have i1 := integrable_normalPDF_sub_mul (h + a) hgc hgb
    have i2 := integrable_normalPDF_sub_mul (h - a) hgc hgb
    have e : ∀ y, normalPDF y * (1 - mixtureDensity a h y) * g y = normalPDF (y - 0) * g y -
        2⁻¹ * (normalPDF (y - (h + a)) * g y + normalPDF (y - (h - a)) * g y) := by
      intro y
      rw [mul_one_sub, sub_mul, normalPDF_mul_mixtureDensity, sub_zero]
      ring
    have i12 : Integrable fun y ↦
        2⁻¹ * (normalPDF (y - (h + a)) * g y + normalPDF (y - (h - a)) * g y) :=
      (i1.add i2).const_mul _
    simp_rw [e]
    rw [integral_sub i0 i12, integral_const_mul, integral_add i1 i2,
      ← hdiff, ← hdiff, ← hdiff, cdfDifference_smul, cdfDifference_smul]
    ring
  have hint : Integrable fun y ↦ normalPDF y * (1 - mixtureDensity a h y) * g y :=
    (integrable_normalPDF_one_sub a h).norm.mono'
      ((continuous_normalPDF.mul (continuous_const.sub
        (continuous_mixtureDensity a h))).mul hgc).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hgb y))
  rw [hD, hcomb, mixtureDistance_eq_integral_max]
  refine integral_mono hint (integrable_normalPDF_one_sub a h).pos_part fun y ↦ ?_
  rcases le_total 0 (normalPDF y * (1 - mixtureDensity a h y)) with hp | hp
  · exact (mul_le_of_le_one_right hp (hg1 y)).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hp (hg0 y)).trans (le_max_right _ _)

end B0142
