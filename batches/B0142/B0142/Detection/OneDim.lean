module

public import B0142.Detection.Crossing
public import B0142.Detection.Distribution

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set

theorem setIntegral_Icc_gaussianReal (k : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) :
    ∫ x in Icc s t, k x ∂gaussianReal 0 1 = ∫ x in s..t, normalPDF x * k x := by
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    integral_gaussianReal_eq]
  congr 1
  ext x
  by_cases hx : x ∈ Icc s t <;> simp [hx]

theorem integral_abs_sub_eq {f g : ℝ → ℝ} {c : ℝ} (hfi : Integrable f (gaussianReal 0 1))
    (hgi : Integrable g (gaussianReal 0 1)) (hcl : ∀ x ≤ c, f x ≤ g x)
    (hcr : ∀ x, c ≤ x → g x ≤ f x) :
    ∫ x, |f x - g x| ∂gaussianReal 0 1 =
      (∫ x in Iic c, g x ∂gaussianReal 0 1 - ∫ x in Iic c, f x ∂gaussianReal 0 1) +
        (∫ x in Ioi c, f x ∂gaussianReal 0 1 - ∫ x in Ioi c, g x ∂gaussianReal 0 1) := by
  rw [← setIntegral_Iic_add_Ioi (k := fun x ↦ |f x - g x|) (hfi.sub hgi).abs c]
  have h1 : ∫ x in Iic c, |f x - g x| ∂gaussianReal 0 1 =
      ∫ x in Iic c, (g x - f x) ∂gaussianReal 0 1 :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [abs_of_nonpos (sub_nonpos.2 (hcl x hx))]; ring
  have h2 : ∫ x in Ioi c, |f x - g x| ∂gaussianReal 0 1 =
      ∫ x in Ioi c, (f x - g x) ∂gaussianReal 0 1 :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      abs_of_nonneg (sub_nonneg.2 (hcr x (le_of_lt hx)))
  rw [h1, h2, integral_sub hgi.integrableOn hfi.integrableOn,
    integral_sub hfi.integrableOn hgi.integrableOn]

theorem setIntegral_Icc_le_half_integral_abs {w : ℝ → ℝ} (hw : Integrable w (gaussianReal 0 1))
    (hw0 : ∫ x, w x ∂gaussianReal 0 1 = 0) (s t : ℝ) :
    ∫ x in Icc s t, -w x ∂gaussianReal 0 1 ≤ (∫ x, |w x| ∂gaussianReal 0 1) / 2 := by
  have hk : Integrable (fun x ↦ (|w x| - w x) / 2) (gaussianReal 0 1) :=
    (hw.abs.sub hw).div_const 2
  calc ∫ x in Icc s t, -w x ∂gaussianReal 0 1
      ≤ ∫ x in Icc s t, (|w x| - w x) / 2 ∂gaussianReal 0 1 :=
        setIntegral_mono_on hw.neg.integrableOn hk.integrableOn measurableSet_Icc fun x _ ↦ by
          linarith [neg_abs_le (w x)]
    _ ≤ ∫ x, (|w x| - w x) / 2 ∂gaussianReal 0 1 :=
        setIntegral_le_integral hk (ae_of_all _ fun x ↦ by
          show (0 : ℝ) ≤ (|w x| - w x) / 2; linarith [le_abs_self (w x)])
    _ = (∫ x, |w x| ∂gaussianReal 0 1) / 2 := by
        rw [integral_div, integral_sub hw.abs hw, hw0, sub_zero]

theorem detection_one_dim {f g : ℝ → ℝ} (hf0 : ∀ z, 0 < f z) (hg0 : ∀ z, 0 < g z)
    (hfm : Monotone f) (hga : Antitone g)
    (hfl : ConvexOn ℝ univ (fun z ↦ log (f z))) (hgl : ConvexOn ℝ univ (fun z ↦ log (g z)))
    (hfi : Integrable f (gaussianReal 0 1)) (hgi : Integrable g (gaussianReal 0 1))
    (hf1 : ∫ x, f x ∂gaussianReal 0 1 = 1) (hg1 : ∫ x, g x ∂gaussianReal 0 1 = 1) :
    ∃ b h c : ℝ, 0 ≤ b ∧ |h| ≤ b ∧
      (∫ x, |f x - g x| ∂gaussianReal 0 1) / 2 =
        normalCDF (c - h + b) - normalCDF (c - h - b) ∧
      ∀ s t, s ≤ c → c ≤ t → cdfDifference b h t - cdfDifference b h s ≤
        (∫ x, |(f x + g x) / 2 - 1| ∂gaussianReal 0 1) / 2 := by
  have hfc := continuous_of_convexOn_log hf0 hfl
  have hgc := continuous_of_convexOn_log hg0 hgl
  obtain ⟨c, hcl, hcr⟩ := exists_crossing hfc hgc hfm hga hfi hgi (hf1.trans hg1.symm)
  have hsf := setIntegral_Iic_add_Ioi hfi c
  have hsg := setIntegral_Iic_add_Ioi hgi c
  rw [hf1] at hsf
  rw [hg1] at hsg
  set p := ∫ x in Iic c, f x ∂gaussianReal 0 1 with hp
  set q := ∫ x in Iic c, g x ∂gaussianReal 0 1 with hq
  have hp0 : 0 < p := setIntegral_pos_of_pos measurableSet_Iic hfi.integrableOn
    (fun x _ ↦ hf0 x) (gaussianReal_Iic_pos c)
  have hp1 : p ≤ normalCDF c := setIntegral_Iic_le_of_monotone hfm hfi hf1 c
  have hq0 : normalCDF c ≤ q := le_setIntegral_Iic_of_antitone hga hgi hg1 c
  have hgpos : 0 < ∫ x in Ioi c, g x ∂gaussianReal 0 1 :=
    setIntegral_pos_of_pos measurableSet_Ioi hgi.integrableOn (fun x _ ↦ hg0 x)
      (gaussianReal_Ioi_pos c)
  have hpI : p ∈ Ioo 0 1 := ⟨hp0, hp1.trans_lt (normalCDF_lt_one c)⟩
  have hqI : q ∈ Ioo 0 1 := ⟨(normalCDF_pos c).trans_le hq0, by linarith⟩
  set α := normalQuantile p with hαdef
  set β := normalQuantile q with hβdef
  have hα : normalCDF α = p := normalCDF_normalQuantile hpI
  have hβ : normalCDF β = q := normalCDF_normalQuantile hqI
  have hαc : α ≤ c := strictMono_normalCDF.le_iff_le.1 (hα ▸ hp1)
  have hcβ : c ≤ β := strictMono_normalCDF.le_iff_le.1 (hβ ▸ hq0)
  refine ⟨(β - α) / 2, c - (α + β) / 2, c, by linarith, abs_le.2 ⟨by linarith, by linarith⟩,
    ?_, ?_⟩
  · rw [integral_abs_sub_eq hfi hgi hcl hcr,
      show c - (c - (α + β) / 2) + (β - α) / 2 = β by ring,
      show c - (c - (α + β) / 2) - (β - α) / 2 = α by ring, hα, hβ]
    linarith
  · intro s t hsc hct
    set m₁ := c - (α + β) / 2 + (β - α) / 2 with hm₁
    set m₂ := c - (α + β) / 2 - (β - α) / 2 with hm₂
    have he₁ := integrable_exp_shift m₁
    have he₂ := integrable_exp_shift m₂
    have hs₁ := setIntegral_Iic_add_Ioi he₁ c
    have hs₂ := setIntegral_Iic_add_Ioi he₂ c
    rw [integral_exp_shift, setIntegral_Iic_exp_shift] at hs₁ hs₂
    have hc₁ : c - m₁ = α := by rw [hm₁]; ring
    have hc₂ : c - m₂ = β := by rw [hm₂]; ring
    rw [hc₁, hα] at hs₁
    rw [hc₂, hβ] at hs₂
    have hf := setIntegral_Icc_sub_nonpos (convexOn_log_sub_affine hfl m₁)
      (fun x ↦ (sign_sub_exp hf0 (fun x ↦ m₁ * x - m₁ ^ 2 / 2) x).1)
      (fun x ↦ (sign_sub_exp hf0 (fun x ↦ m₁ * x - m₁ ^ 2 / 2) x).2) (hfi.sub he₁)
      (by rw [integral_sub hfi.integrableOn he₁.integrableOn, setIntegral_Iic_exp_shift, hc₁,
        hα, sub_self])
      (by rw [integral_sub hfi.integrableOn he₁.integrableOn]; linarith) hsc hct
    have hg := setIntegral_Icc_sub_nonpos (convexOn_log_sub_affine hgl m₂)
      (fun x ↦ (sign_sub_exp hg0 (fun x ↦ m₂ * x - m₂ ^ 2 / 2) x).1)
      (fun x ↦ (sign_sub_exp hg0 (fun x ↦ m₂ * x - m₂ ^ 2 / 2) x).2) (hgi.sub he₂)
      (by rw [integral_sub hgi.integrableOn he₂.integrableOn, setIntegral_Iic_exp_shift, hc₂,
        hβ, sub_self])
      (by rw [integral_sub hgi.integrableOn he₂.integrableOn]; linarith) hsc hct
    have hw : Integrable (fun x ↦ (f x + g x) / 2 - 1) (gaussianReal 0 1) :=
      ((hfi.add hgi).div_const 2).sub (integrable_const 1)
    have hw0 : ∫ x, ((f x + g x) / 2 - 1) ∂gaussianReal 0 1 = 0 := by
      rw [integral_sub (f := fun x ↦ (f x + g x) / 2) (g := fun _ ↦ (1 : ℝ))
        ((hfi.add hgi).div_const 2) (integrable_const 1), integral_div,
        integral_add hfi hgi, hf1, hg1, integral_const, probReal_univ, smul_eq_mul]
      norm_num
    have hbound := setIntegral_Icc_le_half_integral_abs hw hw0 s t
    rw [← integral_normalPDF_one_sub, ← setIntegral_Icc_gaussianReal _ (hsc.trans hct)]
    have hsplit : ∫ x in Icc s t, (1 - mixtureDensity ((β - α) / 2) (c - (α + β) / 2) x)
        ∂gaussianReal 0 1 =
        ∫ x in Icc s t, -((f x + g x) / 2 - 1) ∂gaussianReal 0 1 +
          2⁻¹ * ∫ x in Icc s t, (f x - exp (m₁ * x - m₁ ^ 2 / 2)) ∂gaussianReal 0 1 +
          2⁻¹ * ∫ x in Icc s t, (g x - exp (m₂ * x - m₂ ^ 2 / 2)) ∂gaussianReal 0 1 := by
      have i1 : IntegrableOn (fun x ↦ -((f x + g x) / 2 - 1)) (Icc s t) (gaussianReal 0 1) :=
        hw.neg.integrableOn
      have i2 : IntegrableOn (fun x ↦ 2⁻¹ * (f x - exp (m₁ * x - m₁ ^ 2 / 2))) (Icc s t)
          (gaussianReal 0 1) := ((hfi.sub he₁).const_mul _).integrableOn
      have i3 : IntegrableOn (fun x ↦ 2⁻¹ * (g x - exp (m₂ * x - m₂ ^ 2 / 2))) (Icc s t)
          (gaussianReal 0 1) := ((hgi.sub he₂).const_mul _).integrableOn
      have i12 : IntegrableOn (fun x ↦ -((f x + g x) / 2 - 1) +
          2⁻¹ * (f x - exp (m₁ * x - m₁ ^ 2 / 2))) (Icc s t) (gaussianReal 0 1) := i1.add i2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
        ← integral_add i12 i3]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      simp only [mixtureDensity, hm₁, hm₂]
      ring
    rw [hsplit]
    linarith

end B0142
