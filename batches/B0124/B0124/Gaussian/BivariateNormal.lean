module

public import B0124.Gaussian.ThresholdUnion
public import B0124.Gaussian.Threshold
public import Mathlib.MeasureTheory.Group.IntegralConvolution

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

theorem gaussianReal_map_mul {c : ℝ} {v : ℝ≥0} (hv : (v : ℝ) = c ^ 2) :
    (gaussianReal 0 1).map (fun x ↦ c * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [hv]

theorem integral_integral_add_eq {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C)
    (α β : ℝ) :
    ∫ g, ∫ h, f (α * g + β * h) ∂gaussianReal 0 1 ∂gaussianReal 0 1 =
      ∫ t, f (√(α ^ 2 + β ^ 2) * t) ∂gaussianReal 0 1 := by
  obtain ⟨vα, hvα⟩ : ∃ v : ℝ≥0, (v : ℝ) = α ^ 2 := ⟨⟨α ^ 2, sq_nonneg α⟩, rfl⟩
  obtain ⟨vβ, hvβ⟩ : ∃ v : ℝ≥0, (v : ℝ) = β ^ 2 := ⟨⟨β ^ 2, sq_nonneg β⟩, rfl⟩
  have h1 : ∀ g, ∫ h, f (α * g + β * h) ∂gaussianReal 0 1 =
      ∫ y, f (α * g + y) ∂gaussianReal 0 vβ := fun g ↦ by
    rw [← gaussianReal_map_mul hvβ, integral_map (measurable_const_mul β).aemeasurable
      (f := fun y ↦ f (α * g + y)) (hf.comp (measurable_const_add _)).aestronglyMeasurable]
  have hm2 : StronglyMeasurable (fun x ↦ ∫ y, f (x + y) ∂gaussianReal 0 vβ) :=
    StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦ f (p.1 + p.2))
      (hf.comp measurable_add).stronglyMeasurable
  have h2 : ∫ g, ∫ y, f (α * g + y) ∂gaussianReal 0 vβ ∂gaussianReal 0 1 =
      ∫ x, ∫ y, f (x + y) ∂gaussianReal 0 vβ ∂gaussianReal 0 vα := by
    rw [← gaussianReal_map_mul hvα, integral_map (measurable_const_mul α).aemeasurable
      (f := fun x ↦ ∫ y, f (x + y) ∂gaussianReal 0 vβ) hm2.aestronglyMeasurable]
  have hint : Integrable f (gaussianReal 0 vα ∗ gaussianReal 0 vβ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hC t)
  have h4 : gaussianReal 0 vα ∗ gaussianReal 0 vβ =
      (gaussianReal 0 1).map (fun x ↦ √(α ^ 2 + β ^ 2) * x) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
    refine (gaussianReal_map_mul ?_).symm
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg α) (sq_nonneg β)), NNReal.coe_add, hvα, hvβ]
  simp only [h1]
  rw [h2, ← integral_conv hint, h4,
    integral_map (measurable_const_mul _).aemeasurable hf.aestronglyMeasurable]

theorem integral_indicator_mul_Ioi {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∫ t, (Ioi y).indicator (1 : ℝ → ℝ) (c * t) ∂gaussianReal 0 1 = gaussianTail (y / c) := by
  have h := integral_indicator_affine_Ioi hc 0 y
  simp only [zero_add, sub_zero] at h
  exact h

theorem integral_gaussianTail_affine {α β : ℝ} (hβ : 0 < β) (y : ℝ) :
    ∫ g, gaussianTail ((y - α * g) / β) ∂gaussianReal 0 1 =
      gaussianTail (y / √(α ^ 2 + β ^ 2)) := by
  have hc : 0 < √(α ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : ∀ g, gaussianTail ((y - α * g) / β) =
      ∫ h, (Ioi y).indicator (1 : ℝ → ℝ) (α * g + β * h) ∂gaussianReal 0 1 := fun g ↦
    (integral_indicator_affine_Ioi hβ (α * g) y).symm
  simp only [h1]
  rw [integral_integral_add_eq (measurable_one.indicator measurableSet_Ioi)
    (abs_indicator_one_le (Ioi y)) α β, integral_indicator_mul_Ioi hc]

theorem gaussianReal_real_Iio (z : ℝ) :
    (gaussianReal 0 1).real (Iio z) = 1 - gaussianTail z := by
  have h := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Ici (a := z))
  rw [compl_Ici] at h
  rw [measureReal_def, h, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← measureReal_def, gaussianReal_real_Ici]

theorem integral_indicator_affine_Iio {σ : ℝ} (hσ : 0 < σ) (A z : ℝ) :
    ∫ t, (Iio z).indicator (1 : ℝ → ℝ) (A + σ * t) ∂gaussianReal 0 1 =
      1 - gaussianTail ((z - A) / σ) := by
  have h : (fun t ↦ (Iio z).indicator (1 : ℝ → ℝ) (A + σ * t)) =
      (Iio ((z - A) / σ)).indicator 1 := by
    ext t
    have hiff : A + σ * t < z ↔ t < (z - A) / σ := by
      rw [lt_div_iff₀ hσ]
      constructor <;> intro h <;> linarith
    simp only [Set.indicator_apply, Set.mem_Iio, hiff]
    split_ifs <;> rfl
  rw [h, integral_indicator_one measurableSet_Iio, gaussianReal_real_Iio]

noncomputable def bivariateNormalLowerOrthant (ρ x y : ℝ) : ℝ :=
  ∫ g, (Iic x).indicator (1 : ℝ → ℝ) g * (1 - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)))
    ∂gaussianReal 0 1

theorem indicator_one_mul_bounds (S : Set ℝ) (g c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ S.indicator (1 : ℝ → ℝ) g * c ∧ S.indicator (1 : ℝ → ℝ) g * c ≤ S.indicator 1 g := by
  by_cases hg : g ∈ S
  · simp only [Set.indicator_of_mem hg, Pi.one_apply, one_mul]
    exact ⟨hc0, hc1⟩
  · simp [Set.indicator_of_notMem hg]

theorem measurable_bivariateNormalLowerOrthant_integrand (ρ : ℝ) :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ (Iic q.1.1).indicator (1 : ℝ → ℝ) q.2 *
      (1 - gaussianTail ((q.1.2 - ρ * q.2) / √(1 - ρ ^ 2))) := by
  have h1 : (fun q : (ℝ × ℝ) × ℝ ↦ (Iic q.1.1).indicator (1 : ℝ → ℝ) q.2) =
      {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1}.indicator 1 := by
    ext q
    by_cases h : q.2 ≤ q.1.1
    · rw [Set.indicator_of_mem (show q.2 ∈ Iic q.1.1 from h),
        Set.indicator_of_mem (show q ∈ {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1} from h)]
      rfl
    · rw [Set.indicator_of_notMem (show q.2 ∉ Iic q.1.1 from h),
        Set.indicator_of_notMem (show q ∉ {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1} from h)]
  have hm1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (Iic q.1.1).indicator (1 : ℝ → ℝ) q.2 := by
    rw [h1]
    exact measurable_one.indicator (measurableSet_le (by fun_prop) (by fun_prop))
  exact hm1.mul (measurable_const.sub (continuous_gaussianTail.measurable.comp (by fun_prop)))

theorem measurable_bivariateNormalLowerOrthant (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bivariateNormalLowerOrthant ρ p.1 p.2 :=
  (StronglyMeasurable.integral_prod_right'
    (measurable_bivariateNormalLowerOrthant_integrand ρ).stronglyMeasurable).measurable

theorem integrable_indicator_one_mul {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ}
    (hf : Measurable f) (h0 : ∀ g, 0 ≤ f g) (h1 : ∀ g, f g ≤ 1) :
    Integrable (fun g ↦ S.indicator (1 : ℝ → ℝ) g * f g) (gaussianReal 0 1) :=
  (integrable_const 1).mono' ((measurable_one.indicator hS).mul hf).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by
      obtain ⟨a, b⟩ := indicator_one_mul_bounds S g (f g) (h0 g) (h1 g)
      rw [Real.norm_eq_abs, abs_of_nonneg a]
      exact b.trans (by by_cases hg : g ∈ S <;> simp [hg]))

theorem bivariateNormalLowerOrthant_nonneg (ρ x y : ℝ) : 0 ≤ bivariateNormalLowerOrthant ρ x y :=
  integral_nonneg fun g ↦ (indicator_one_mul_bounds _ g _
    (by linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))])
    (by linarith [gaussianTail_nonneg ((y - ρ * g) / √(1 - ρ ^ 2))])).1

theorem bivariateNormalLowerOrthant_le_left (ρ x y : ℝ) :
    bivariateNormalLowerOrthant ρ x y ≤ 1 - gaussianTail x := by
  rw [← gaussianReal_real_Iic, ← integral_indicator_one measurableSet_Iic]
  refine integral_mono (integrable_indicator_one_mul measurableSet_Iic
    (measurable_const.sub (continuous_gaussianTail.measurable.comp (by fun_prop)))
    (fun g ↦ by linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))])
    (fun g ↦ by linarith [gaussianTail_nonneg ((y - ρ * g) / √(1 - ρ ^ 2))]))
    ((integrable_const 1).indicator measurableSet_Iic) fun g ↦ ?_
  exact (indicator_one_mul_bounds _ g _
    (by linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))])
    (by linarith [gaussianTail_nonneg ((y - ρ * g) / √(1 - ρ ^ 2))])).2

theorem sqrt_sq_add_one_sub_sq {ρ : ℝ} (hρ : ρ ^ 2 < 1) : √(ρ ^ 2 + √(1 - ρ ^ 2) ^ 2) = 1 := by
  rw [Real.sq_sqrt (by linarith)]
  simp

theorem integral_gaussianTail_correlated {ρ : ℝ} (hρ : ρ ^ 2 < 1) (y : ℝ) :
    ∫ g, gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)) ∂gaussianReal 0 1 = gaussianTail y := by
  rw [integral_gaussianTail_affine (Real.sqrt_pos.2 (by linarith)), sqrt_sq_add_one_sub_sq hρ,
    div_one]

theorem bivariateNormalLowerOrthant_le_right {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ) :
    bivariateNormalLowerOrthant ρ x y ≤ 1 - gaussianTail y := by
  have hm : Measurable fun g ↦ 1 - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)) :=
    measurable_const.sub (continuous_gaussianTail.measurable.comp (by fun_prop))
  have hi : Integrable (fun g ↦ 1 - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)))
      (gaussianReal 0 1) :=
    (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (by linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))])]
      linarith [gaussianTail_nonneg ((y - ρ * g) / √(1 - ρ ^ 2))])
  have h1 : ∫ g, (1 - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))) ∂gaussianReal 0 1 =
      1 - gaussianTail y := by
    have hT : Integrable (fun g ↦ gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)))
        (gaussianReal 0 1) :=
      (integrable_const 1).mono' (continuous_gaussianTail.measurable.comp
        (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianTail_nonneg _)]
          exact gaussianTail_le_one _)
    rw [integral_sub (integrable_const 1) hT, integral_gaussianTail_correlated hρ]
    simp
  rw [← h1]
  refine integral_mono (integrable_indicator_one_mul measurableSet_Iic hm
    (fun g ↦ by linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))])
    (fun g ↦ by linarith [gaussianTail_nonneg ((y - ρ * g) / √(1 - ρ ^ 2))])) hi fun g ↦ ?_
  have hc0 : 0 ≤ 1 - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)) := by
    linarith [gaussianTail_le_one ((y - ρ * g) / √(1 - ρ ^ 2))]
  by_cases hg : g ∈ Iic x
  · simp [Set.indicator_of_mem hg]
  · simp only [Set.indicator_of_notMem hg, zero_mul]
    exact hc0

theorem integrable_gaussianTail_comp {u : ℝ → ℝ} (hu : Measurable u) :
    Integrable (fun g ↦ gaussianTail (u g)) (gaussianReal 0 1) :=
  (integrable_const 1).mono' (continuous_gaussianTail.measurable.comp hu).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianTail_nonneg _)]
      exact gaussianTail_le_one _)

theorem one_sub_bivariateNormalLowerOrthant_eq {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ) :
    1 - bivariateNormalLowerOrthant ρ x y = gaussianTail x + gaussianTail y -
      ∫ g, (Ioi x).indicator (1 : ℝ → ℝ) g * gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))
        ∂gaussianReal 0 1 := by
  have hm : Measurable fun g ↦ (y - ρ * g) / √(1 - ρ ^ 2) := by fun_prop
  have hT := integrable_gaussianTail_comp hm
  have hI : Integrable ((Ioi x).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator measurableSet_Ioi
  have hIT : Integrable (fun g ↦ (Ioi x).indicator (1 : ℝ → ℝ) g *
      gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))) (gaussianReal 0 1) :=
    integrable_indicator_one_mul (measurableSet_Ioi (a := x))
      (continuous_gaussianTail.measurable.comp hm) (fun g ↦ gaussianTail_nonneg _)
      (fun g ↦ gaussianTail_le_one _)
  have hpt : ∀ g, (Iic x).indicator (1 : ℝ → ℝ) g * (1 - gaussianTail ((y - ρ * g) /
      √(1 - ρ ^ 2))) = 1 - (Ioi x).indicator 1 g - gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)) +
        (Ioi x).indicator 1 g * gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2)) := fun g ↦ by
    by_cases hg : g ≤ x
    · have h1 : g ∈ Iic x := hg
      have h2 : g ∉ Ioi x := fun h ↦ absurd h (not_lt.2 hg)
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · have h1 : g ∉ Iic x := hg
      have h2 : g ∈ Ioi x := lt_of_not_ge hg
      simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
  have h1 : Integrable (fun g ↦ 1 - (Ioi x).indicator (1 : ℝ → ℝ) g) (gaussianReal 0 1) :=
    (integrable_const 1).sub hI
  have h2 : Integrable (fun g ↦ 1 - (Ioi x).indicator (1 : ℝ → ℝ) g -
      gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))) (gaussianReal 0 1) := h1.sub hT
  unfold bivariateNormalLowerOrthant
  simp only [hpt]
  rw [integral_add h2 hIT, integral_sub h1 hT, integral_sub (integrable_const 1) hI,
    integral_indicator_one measurableSet_Ioi, integral_gaussianTail_correlated hρ]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [show (gaussianReal 0 1).real (Ioi x) = gaussianTail x from rfl]
  ring

theorem one_sub_bivariateNormalLowerOrthant_le {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ) :
    1 - bivariateNormalLowerOrthant ρ x y ≤ gaussianTail x + gaussianTail y := by
  rw [one_sub_bivariateNormalLowerOrthant_eq hρ]
  have : 0 ≤ ∫ g, (Ioi x).indicator (1 : ℝ → ℝ) g * gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))
      ∂gaussianReal 0 1 :=
    integral_nonneg fun g ↦ (indicator_one_mul_bounds _ g _ (gaussianTail_nonneg _)
      (gaussianTail_le_one _)).1
  linarith

theorem le_one_sub_bivariateNormalLowerOrthant {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (x y : ℝ) :
    gaussianTail x + gaussianTail y - gaussianTail ((x + y) / √(2 + 2 * ρ)) ≤
      1 - bivariateNormalLowerOrthant ρ x y := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [one_sub_bivariateNormalLowerOrthant_eq hρ]
  have hm : Measurable fun g ↦ (y - ρ * g) / √(1 - ρ ^ 2) := by fun_prop
  have hm2 : Measurable fun g ↦ (x + y - (1 + ρ) * g) / √(1 - ρ ^ 2) := by fun_prop
  have hle : ∫ g, (Ioi x).indicator (1 : ℝ → ℝ) g * gaussianTail ((y - ρ * g) / √(1 - ρ ^ 2))
      ∂gaussianReal 0 1 ≤ ∫ g, gaussianTail ((x + y - (1 + ρ) * g) / √(1 - ρ ^ 2))
        ∂gaussianReal 0 1 := by
    refine integral_mono (integrable_indicator_one_mul measurableSet_Ioi
      (continuous_gaussianTail.measurable.comp hm) (fun g ↦ gaussianTail_nonneg _)
      (fun g ↦ gaussianTail_le_one _)) (integrable_gaussianTail_comp hm2) fun g ↦ ?_
    by_cases hg : x < g
    · rw [Set.indicator_of_mem (show g ∈ Ioi x from hg), Pi.one_apply, one_mul]
      refine antitone_gaussianTail (div_le_div_of_nonneg_right ?_ hσ.le)
      linarith
    · rw [Set.indicator_of_notMem (show g ∉ Ioi x from hg), zero_mul]
      exact gaussianTail_nonneg _
  have e : ∫ g, gaussianTail ((x + y - (1 + ρ) * g) / √(1 - ρ ^ 2)) ∂gaussianReal 0 1 =
      gaussianTail ((x + y) / √(2 + 2 * ρ)) := by
    rw [integral_gaussianTail_affine hσ, Real.sq_sqrt (by linarith)]
    congr 3
    ring
  linarith

theorem bivariateNormalLowerOrthant_eq_integral {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ) :
    bivariateNormalLowerOrthant ρ x y = ∫ g, ∫ h, (Iic x).indicator (1 : ℝ → ℝ) g *
      (Iic y).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 := by
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  unfold bivariateNormalLowerOrthant
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_indicator_affine_Iic hσ]

theorem bivariateNormalLowerOrthant_eq_integral_Iio {ρ : ℝ} (hρ : ρ ^ 2 < 1) (x y : ℝ) :
    bivariateNormalLowerOrthant ρ x y = ∫ g, ∫ h, (Iio x).indicator (1 : ℝ → ℝ) g *
      (Iio y).indicator (1 : ℝ → ℝ) (ρ * g + √(1 - ρ ^ 2) * h) ∂gaussianReal 0 1
        ∂gaussianReal 0 1 := by
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  unfold bivariateNormalLowerOrthant
  have hae : (Iio x).indicator (1 : ℝ → ℝ) =ᵐ[gaussianReal 0 1] (Iic x).indicator 1 :=
    indicator_ae_eq_of_ae_eq_set (Iio_ae_eq_Iic' (measure_singleton x))
  refine integral_congr_ae ?_
  filter_upwards [hae] with g hg
  rw [integral_const_mul, integral_indicator_affine_Iio hσ, hg]

end B0124
