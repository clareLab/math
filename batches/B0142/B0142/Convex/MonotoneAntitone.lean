module

public import B0142.Convex.Secant
public import B0142.HeatSemigroup.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem abs_sub_integral_le_of_monotone_antitone {f g : ℝ → ℝ} (hfpos : ∀ x, 0 < f x)
    (hgpos : ∀ x, 0 < g x)
    (hfm : Monotone f) (hga : Antitone g) (hfc : ConvexOn ℝ univ f) (hgc : ConvexOn ℝ univ g)
    (hfl : ConvexOn ℝ univ (fun x ↦ log (f x))) (hgl : ConvexOn ℝ univ (fun x ↦ log (g x)))
    (hfi : Integrable f (gaussianReal 0 1))
    (hint : Integrable (fun z ↦ |f z + g z - 1|) (gaussianReal 0 1)) {η : ℝ}
    (hη : ∫ z, |f z + g z - 1| ∂gaussianReal 0 1 ≤ η) (z : ℝ) :
    |f z - ∫ x, f x ∂gaussianReal 0 1| ≤
      60000 * (√((∫ x, f x ∂gaussianReal 0 1) * η) + η) * (1 + |z|) +
        max (f z + g z - 1) 0 := by
  set γ := gaussianReal 0 1 with hγ
  obtain ⟨p, hp⟩ : ∃ p, p = ∫ x, f x ∂γ := ⟨_, rfl⟩
  rw [← hp]
  obtain ⟨hS, hV⟩ := convexOn_near_one (H := f + g) (hfc.add hgc) hint hη
  have hη0 : 0 ≤ η := le_trans (integral_nonneg fun z ↦ abs_nonneg _) hη
  have hS1 := hS 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hS2 := hS (-1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [Pi.add_apply] at hS1 hS2
  rw [abs_le] at hS1 hS2
  norm_num at hS1 hS2
  obtain ⟨hS1l, hS1u⟩ := hS1
  obtain ⟨hS2l, hS2u⟩ := hS2
  have hV0 := hV (1 / 2) (by norm_num [abs_of_pos])
  simp only [Pi.add_apply] at hV0
  rw [abs_le] at hV0
  have hqf := sq_sub_le_of_convexOn_log hfpos hfl 0 (1 / 2)
  have hqg := sq_sub_le_of_convexOn_log hgpos hgl 0 (1 / 2)
  norm_num at hqf hqg
  have hf0 := hfpos (1 / 2)
  have hg0 := hgpos (1 / 2)
  have hΔf : 0 ≤ f (1 / 2) - 2 * f 0 + f (-1 / 2) := by
    by_contra h
    push Not at h
    have : f (1 / 2) * (f (1 / 2) - 2 * f 0 + f (-1 / 2)) < 0 := mul_neg_of_pos_of_neg hf0 h
    nlinarith [sq_nonneg (f (1 / 2) - f 0)]
  have hΔg : 0 ≤ g (1 / 2) - 2 * g 0 + g (-1 / 2) := by
    by_contra h
    push Not at h
    have : g (1 / 2) * (g (1 / 2) - 2 * g 0 + g (-1 / 2)) < 0 := mul_neg_of_pos_of_neg hg0 h
    nlinarith [sq_nonneg (g (1 / 2) - g 0)]
  have hΔf' : f (1 / 2) - 2 * f 0 + f (-1 / 2) ≤ 5832 * η := by linarith
  have hfh : f (1 / 2) * (5 / 1458) ≤ p := by
    have hI : (5 : ℝ) / 1458 ≤ γ.real (Icc (1 / 2) 3) := by
      rw [measureReal_def]
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
      refine le_trans (le_of_eq ?_) (gaussianReal_Icc_ge (by norm_num) (by norm_num [abs_of_pos])
        (by norm_num))
      norm_num
    have h1 : ∫ x in Icc (1 / 2) 3, f x ∂γ ≤ p :=
      by rw [hp]; exact setIntegral_le_integral hfi (ae_of_all _ fun x ↦ (hfpos x).le)
    have h2 : ∫ x in Icc (1 / 2) 3, f (1 / 2) ∂γ ≤ ∫ x in Icc (1 / 2) 3, f x ∂γ :=
      setIntegral_mono_on (integrable_const _).integrableOn hfi.integrableOn measurableSet_Icc
        fun x hx ↦ hfm hx.1
    rw [setIntegral_const, smul_eq_mul] at h2
    nlinarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hfh
  have hfh' : f (1 / 2) ≤ 292 * p := by nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * (f (1 / 2) - f 0) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    have := hfm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hσsq : σ ^ 2 ≤ 3000 ^ 2 * (p * η) := by
    have h1 : f (1 / 2) * (f (1 / 2) - 2 * f 0 + f (-1 / 2)) ≤ 292 * p * (5832 * η) :=
      mul_le_mul hfh' hΔf' hΔf (by positivity)
    have hpη : 0 ≤ p * η := mul_nonneg hp0 hη0
    rw [hσ]
    nlinarith
  have hσle : σ ≤ 3000 * √(p * η) := by
    have h1 := Real.sqrt_le_sqrt hσsq
    rw [Real.sqrt_sq hσ0, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
    exact h1
  have hloc : ∀ x, |f x - f 0| ≤ max (f x + g x - 1) 0 + (16038 * η + (5832 * η + σ)) +
      (5832 * η + σ) * |x| := by
    intro x
    have hm := le_max_left (f x + g x - 1) 0
    have hm0 := le_max_right (f x + g x - 1) 0
    have hk : 0 ≤ (5832 * η + σ) * |x| := mul_nonneg (by positivity) (abs_nonneg _)
    have hσ2 : 2 * (f 0 - f (-1 / 2)) ≤ σ := by linarith only [hσ, hΔf]
    rcases lt_or_ge (1 / 2) x with hx | hx
    · have hsl := hgc.slope_mono_adjacent (mem_univ 0) (mem_univ x)
        (by norm_num : (0 : ℝ) < 1 / 2) hx
      have hsl' := (le_div_iff₀ (sub_pos.2 hx)).1 hsl
      have e1 : (g (1 / 2) - g 0) / (1 / 2 - 0) = 2 * (g (1 / 2) - g 0) := by ring
      rw [e1] at hsl'
      have hfx : f 0 ≤ f x := hfm (by linarith only [hx])
      have h1 : -(2 * (g (1 / 2) - g 0)) ≤ 5832 * η + σ := by linarith only [hS1l, hσ]
      have h2 : -(2 * (g (1 / 2) - g 0)) * (x - 1 / 2) ≤ (5832 * η + σ) * (x - 1 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by linarith only [hx])
      rw [abs_of_nonneg (by linarith only [hfx] : 0 ≤ f x - f 0),
        abs_of_pos (by linarith only [hx] : 0 < x)]
      linarith only [hm, hsl', h2, hV0.1, hσ, hη0, hσ0]
    rcases le_or_gt 0 x with hx0 | hx0
    · have h1 : f 0 ≤ f x := hfm hx0
      have h2 : f x ≤ f (1 / 2) := hfm hx
      rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ f x - f 0)]
      linarith only [h1, h2, hσ, hm0, hk, hη0, hσ0]
    rcases le_or_gt (-1 / 2) x with hx1 | hx1
    · have h1 : f x ≤ f 0 := hfm hx0.le
      have h2 : f (-1 / 2) ≤ f x := hfm hx1
      rw [abs_of_nonpos (by linarith only [h1] : f x - f 0 ≤ 0)]
      linarith only [h1, h2, hσ2, hm0, hk, hη0, hσ0]
    · have h1 : f x ≤ f 0 := hfm hx0.le
      have hsl := slope_le_slope_of_convexOn hfc hx0 (by norm_num : (-1 / 2 : ℝ) < 0) hx1.le
        le_rfl
      have hsl' := (div_le_iff₀ (sub_pos.2 hx0)).1 hsl
      have e1 : (f 0 - f (-1 / 2)) / (0 - -1 / 2) = 2 * (f 0 - f (-1 / 2)) := by ring
      rw [e1] at hsl'
      rw [abs_of_nonpos (by linarith only [h1] : f x - f 0 ≤ 0),
        abs_of_neg (by linarith only [hx0] : x < 0)]
      have h4 : 2 * (f 0 - f (-1 / 2)) * -x ≤ σ * -x :=
        mul_le_mul_of_nonneg_right hσ2 (by linarith only [hx0])
      have h5 : σ * -x ≤ (5832 * η + σ) * -x :=
        mul_le_mul_of_nonneg_right (by linarith only [hη0]) (by linarith only [hx0])
      linarith only [hsl', h4, h5, hm0, hη0, hσ0]
  have hgm : Measurable g := hga.measurable
  have hHm : AEStronglyMeasurable (fun x ↦ f x + g x - 1) γ :=
    (hfi.aestronglyMeasurable.add hgm.aestronglyMeasurable).sub aestronglyMeasurable_const
  have hmaxi : Integrable (fun x ↦ max (f x + g x - 1) 0) γ :=
    hint.mono' (hHm.sup aestronglyMeasurable_const) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hmax : ∫ x, max (f x + g x - 1) 0 ∂γ ≤ η :=
    le_trans (integral_mono hmaxi hint fun x ↦ max_le (le_abs_self _) (abs_nonneg _)) hη
  have hBi : Integrable (fun x ↦ max (f x + g x - 1) 0 + (16038 * η + (5832 * η + σ)) +
      (5832 * η + σ) * |x|) γ :=
    (hmaxi.add (integrable_const _)).add (integrable_abs_gaussianReal.const_mul _)
  have hdiff : |f 0 - p| ≤ η + (16038 * η + (5832 * η + σ)) + (5832 * η + σ) := by
    have h1 : p - f 0 = ∫ x, (f x - f 0) ∂γ := by
      rw [integral_sub hfi (integrable_const _), integral_const]
      simp [hp]
    have h2 : |∫ x, (f x - f 0) ∂γ| ≤ ∫ x, (max (f x + g x - 1) 0 +
        (16038 * η + (5832 * η + σ)) + (5832 * η + σ) * |x|) ∂γ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hBi (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hloc x)
    rw [integral_add (f := fun x ↦ max (f x + g x - 1) 0 + (16038 * η + (5832 * η + σ)))
      (hmaxi.add (integrable_const _)) (integrable_abs_gaussianReal.const_mul _),
      integral_add hmaxi (integrable_const _), integral_const, integral_const_mul] at h2
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h2
    have h3 := integral_abs_gaussianReal_le
    have h4 : (5832 * η + σ) * ∫ x, |x| ∂γ ≤ 5832 * η + σ := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 5832 * η + σ)
      linarith
    rw [abs_sub_comm, h1]
    linarith
  have hz := hloc z
  have htri : |f z - p| ≤ |f z - f 0| + |f 0 - p| := abs_sub_le _ _ _
  have hsq0 : 0 ≤ √(p * η) := Real.sqrt_nonneg _
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hkey : (5832 * η + σ) * |z| ≤ (5832 * η + 3000 * √(p * η)) * |z| :=
    mul_le_mul_of_nonneg_right (by linarith) hz0
  have hfin : 16038 * η + (5832 * η + σ) + (5832 * η + 3000 * √(p * η)) * |z| +
      (η + (16038 * η + (5832 * η + σ)) + (5832 * η + σ)) ≤
      60000 * (√(p * η) + η) * (1 + |z|) := by
    have m1 := mul_nonneg hη0 hz0
    have m2 := mul_nonneg hsq0 hz0
    linarith only [hσle, hη0, hsq0, m1, m2]
  linarith only [htri, hz, hdiff, hkey, hfin]

end B0142
