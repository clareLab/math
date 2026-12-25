module

public import B0124.Gaussian.SpectralGap
public import B0124.Partition.Banded
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem mehlerKernel_comm (s : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel s x z = mehlerKernel s z x := by
  unfold mehlerKernel
  rw [real_inner_comm, add_comm (‖x‖ ^ 2)]

noncomputable def correlatedQuadraticForm (ρ : ℝ) (a b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ ^ 2 * ‖a‖ ^ 2 - 2 * ρ * ⟪a, b⟫ + ρ ^ 2 * ‖b‖ ^ 2

theorem measurable_correlatedQuadraticForm (ρ : ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      correlatedQuadraticForm ρ q.1 q.2 := by
  unfold correlatedQuadraticForm
  fun_prop

theorem abs_correlatedQuadraticForm_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (a b : EuclideanSpace ℝ (Fin n)) :
    |correlatedQuadraticForm ρ a b| ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  unfold correlatedQuadraticForm
  have h1 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have h2 : |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have h3 : |ρ| ≤ 1 := abs_le.2 hρ
  have h4 : 2 * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h5 : |2 * ρ * ⟪a, b⟫| ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a‖)
  have h7 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖b‖)
  have h8 := abs_le.1 h5
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ρ, sq_nonneg ‖a‖, sq_nonneg ‖b‖]

theorem mehlerKernel_eq_mul_exp {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (x z a b : EuclideanSpace ℝ (Fin n)) :
    mehlerKernel ρ a b = mehlerKernel ρ x z * exp ((correlatedQuadraticForm ρ x z -
      correlatedQuadraticForm ρ a b) / (2 * (1 - ρ ^ 2))) := by
  have h : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  unfold mehlerKernel correlatedQuadraticForm
  rw [mul_assoc ((√(1 - ρ ^ 2)) ^ n)⁻¹, ← exp_add]
  congr 2
  field_simp
  ring

theorem measurable_mehlerKernel (ρ : ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ q.1 q.2 := by
  unfold mehlerKernel
  fun_prop

theorem integrable_mehlerKernel {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ mehlerKernel ρ x z) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine Integrable.of_integral_ne_zero ?_
  have h := integral_comp_eq_integral_mul_mehlerKernel hρ x (fun _ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [← h]
  exact one_ne_zero

theorem map_correlated_eq_withDensity {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
      (fun p ↦ (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).withDensity
        (fun q ↦ ENNReal.ofReal (mehlerKernel ρ q.1 q.2)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by fun_prop
  ext S hS
  rw [Measure.map_apply hΨ hS, Measure.prod_apply (hΨ hS), withDensity_apply _ hS,
    ← lintegral_indicator hS,
    lintegral_prod _ (((measurable_mehlerKernel ρ).ennreal_ofReal.indicator hS).aemeasurable)]
  refine lintegral_congr fun x ↦ ?_
  have hSx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
  have hf : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦ ρ • x + √(1 - ρ ^ 2) • w := by
    fun_prop
  have e1 : Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2)) ⁻¹' S) =
      (fun w ↦ ρ • x + √(1 - ρ ^ 2) • w) ⁻¹' (Prod.mk x ⁻¹' S) := rfl
  have hint : Integrable ((Prod.mk x ⁻¹' S).indicator fun z ↦ mehlerKernel ρ x z) γ :=
    (integrable_mehlerKernel hρ x).indicator hSx
  have e2 : γ.real ((fun w ↦ ρ • x + √(1 - ρ ^ 2) • w) ⁻¹' (Prod.mk x ⁻¹' S)) =
      ∫ z, (Prod.mk x ⁻¹' S).indicator (fun z ↦ mehlerKernel ρ x z) z ∂γ := by
    rw [← integral_indicator_one (hf hSx)]
    have e3 : ∀ w, ((fun w ↦ ρ • x + √(1 - ρ ^ 2) • w) ⁻¹' (Prod.mk x ⁻¹' S)).indicator 1 w =
        (Prod.mk x ⁻¹' S).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
          (ρ • x + √(1 - ρ ^ 2) • w) := fun w ↦ by
      by_cases hw : ρ • x + √(1 - ρ ^ 2) • w ∈ Prod.mk x ⁻¹' S
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ _ from hw)]
        rfl
      · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ _ from hw)]
    simp_rw [e3]
    rw [integral_comp_eq_integral_mul_mehlerKernel hρ]
    congr 1
    ext z
    by_cases hz : z ∈ Prod.mk x ⁻¹' S
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  rw [e1, ← ofReal_measureReal, e2, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ indicator_nonneg (fun z _ ↦ (mehlerKernel_pos hρ x z).le) z)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ Prod.mk x ⁻¹' S
  · rw [indicator_of_mem hz, indicator_of_mem (show (x, z) ∈ S from hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show (x, z) ∉ S from hz),
      ENNReal.ofReal_zero]

theorem noiseStability_eq_integral_correlated {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : MeasurableSet C) :
    noiseStability ρ C = ∫ p, C.indicator 1 p.1 * C.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  integral_mul_ornsteinUhlenbeck_eq (linearGrowth_indicator hC) (linearGrowth_indicator hC) hρ

theorem ofReal_noiseStability {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : MeasurableSet C) :
    ENNReal.ofReal (noiseStability ρ C) = ∫⁻ q, ENNReal.ofReal (mehlerKernel ρ q.1 q.2)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by fun_prop
  have hI : Measurable ((C ×ˢ C).indicator (1 : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ≥0∞)) := measurable_one.indicator (hC.prod hC)
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      C.indicator 1 p.1 * C.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) (γ.prod γ) :=
    integrable_mul_comp_prod_add (linearGrowth_indicator hC) (linearGrowth_indicator hC) hρ'
  rw [noiseStability_eq_integral_correlated hρ' hC, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
  have e1 : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (C.indicator 1 p.1 * C.indicator 1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) =
        (C ×ˢ C).indicator 1 (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := fun p ↦ by
    by_cases h1 : p.1 ∈ C <;> by_cases h2 : ρ • p.1 + √(1 - ρ ^ 2) • p.2 ∈ C <;>
      simp [h1, h2, indicator_of_mem, indicator_of_notMem, mem_prod]
  simp_rw [e1]
  rw [← lintegral_map hI hΨ, map_correlated_eq_withDensity hρ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_mehlerKernel ρ).ennreal_ofReal hI,
    Measure.prod_restrict, ← lintegral_indicator (hC.prod hC)]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ C ×ˢ C
  · simp [indicator_of_mem hq]
  · simp [indicator_of_notMem hq]

theorem abs_indicator_mul_sub_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    {B : Set (EuclideanSpace ℝ (Fin n))} {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x y : EuclideanSpace ℝ (Fin n)) :
    |B.indicator 1 x * B.indicator 1 y *
      (correlatedQuadraticForm ρ x y - correlatedQuadraticForm ρ (T x) (T y))| ≤
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) +
        2 * (B.indicator (fun z ↦ ‖T z‖ ^ 2) x + B.indicator (fun z ↦ ‖T z‖ ^ 2) y) := by
  have h1 := abs_correlatedQuadraticForm_le hρ x y
  have h2 := abs_correlatedQuadraticForm_le hρ (T x) (T y)
  have hx0 : 0 ≤ B.indicator (fun z ↦ ‖T z‖ ^ 2) x := indicator_nonneg (fun _ _ ↦ by positivity) _
  have hy0 : 0 ≤ B.indicator (fun z ↦ ‖T z‖ ^ 2) y := indicator_nonneg (fun _ _ ↦ by positivity) _
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem hy]
    simp only [Pi.one_apply, one_mul]
    have := abs_sub (correlatedQuadraticForm ρ x y) (correlatedQuadraticForm ρ (T x) (T y))
    linarith
  all_goals
    simp only [indicator_of_notMem, hx, hy, not_false_eq_true, zero_mul, mul_zero, abs_zero]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

theorem integrable_mehlerKernel_prod {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ q.1 q.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by fun_prop
  have hnn : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      0 ≤ mehlerKernel ρ q.1 q.2 := fun q ↦ (mehlerKernel_pos hρ q.1 q.2).le
  have h1 : (((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun p ↦ (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2))) univ = 1 := by
    rw [Measure.map_apply hΨ MeasurableSet.univ, preimage_univ, measure_univ]
  rw [map_correlated_eq_withDensity hρ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  refine ⟨(measurable_mehlerKernel ρ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), h1]
  exact ENNReal.one_lt_top

theorem integrable_correlated_iff {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      G (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ↔
    Integrable (fun q ↦ G q * mehlerKernel ρ q.1 q.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by fun_prop
  have e : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (ENNReal.ofReal (mehlerKernel ρ q.1 q.2)).toReal = mehlerKernel ρ q.1 q.2 :=
    fun q ↦ ENNReal.toReal_ofReal (mehlerKernel_pos hρ q.1 q.2).le
  have h := integrable_map_measure (μ := γ.prod γ) hG.aestronglyMeasurable hΨ.aemeasurable
  rw [map_correlated_eq_withDensity hρ, integrable_withDensity_iff
    (measurable_mehlerKernel ρ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  simp only [e] at h
  exact h.symm

theorem integral_correlated_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G) :
    ∫ p, G (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) =
    ∫ q, G q * mehlerKernel ρ q.1 q.2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hΨ : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) := by fun_prop
  have e : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (ENNReal.ofReal (mehlerKernel ρ q.1 q.2)).toReal = mehlerKernel ρ q.1 q.2 :=
    fun q ↦ ENNReal.toReal_ofReal (mehlerKernel_pos hρ q.1 q.2).le
  have h := integral_map (μ := γ.prod γ) hΨ.aemeasurable hG.aestronglyMeasurable
  rw [map_correlated_eq_withDensity hρ, integral_withDensity_eq_integral_toReal_smul
    (measurable_mehlerKernel ρ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  simp only [e, smul_eq_mul]
  ring

theorem integral_mehlerKernel_restrict {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : MeasurableSet C) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ q.1 q.2) (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C)) ∧
    ∫ q, mehlerKernel ρ q.1 q.2 ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C) = noiseStability ρ C := by
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ q.1 q.2) (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C)) := by
    rw [Measure.prod_restrict]
    exact (integrable_mehlerKernel_prod hρ).restrict
  have hnn : 0 ≤ᵐ[((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict C)]
      fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ mehlerKernel ρ q.1 q.2 :=
    ae_of_all _ fun q ↦ (mehlerKernel_pos hρ q.1 q.2).le
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    ← ofReal_noiseStability hρ hC,
    ENNReal.toReal_ofReal (noiseStability_nonneg_of_measurableSet hC)]

theorem noiseStability_mul_exp_le {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Measurable T) {κ : ℝ≥0∞}
    (hκ : κ ≠ ∞) (hmap : ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).map T =
      κ • (stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A)
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (B ×ˢ B).indicator (fun q ↦ correlatedQuadraticForm ρ q.1 q.2 -
        correlatedQuadraticForm ρ (T q.1) (T q.2)) (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))))
    (hB0 : 0 < noiseStability ρ B) :
    noiseStability ρ B * exp ((∫ p, (B ×ˢ B).indicator (fun q ↦
      correlatedQuadraticForm ρ q.1 q.2 - correlatedQuadraticForm ρ (T q.1) (T q.2))
        (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) /
        (2 * (1 - ρ ^ 2)) / noiseStability ρ B) ≤ κ.toReal ^ 2 * noiseStability ρ A := by
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      g = fun q ↦ correlatedQuadraticForm ρ q.1 q.2 -
        correlatedQuadraticForm ρ (T q.1) (T q.2) := ⟨_, rfl⟩
  rw [← hg] at hint ⊢
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ p, (B ×ˢ B).indicator g (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * (1 - ρ ^ 2) := ⟨_, rfl⟩
  rw [← hI, ← hk]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = I / k / noiseStability ρ B := ⟨_, rfl⟩
  rw [← hc]
  have hk0 : 0 < k := by rw [hk]; nlinarith [hρ.1, hρ.2]
  have hkne : k ≠ 0 := hk0.ne'
  have hgm : Measurable g := by
    rw [hg]
    unfold correlatedQuadraticForm
    fun_prop
  have hGm : Measurable ((B ×ˢ B).indicator g) := hgm.indicator (hB.prod hB)
  have hGM := (integrable_correlated_iff hρ hGm).1 hint
  have hGMeq := integral_correlated_eq hρ hGm
  rw [← hI] at hGMeq
  have hνν : ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B) =
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).restrict (B ×ˢ B) := by
    rw [Measure.prod_restrict]
  have e1 : ∀ q, (B ×ˢ B).indicator g q * mehlerKernel ρ q.1 q.2 =
      (B ×ˢ B).indicator (fun q ↦ g q * mehlerKernel ρ q.1 q.2) q := fun q ↦ by
    by_cases hq : q ∈ B ×ˢ B
    · simp [indicator_of_mem hq]
    · simp [indicator_of_notMem hq]
  simp only [e1] at hGM hGMeq
  have hgM : Integrable (fun q ↦ g q * mehlerKernel ρ q.1 q.2)
      (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)) := by
    rw [hνν]
    exact (integrable_indicator_iff (hB.prod hB)).1 hGM
  have hIeq : ∫ q, g q * mehlerKernel ρ q.1 q.2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B) = I := by
    rw [hνν, ← integral_indicator (hB.prod hB), hGMeq]
  obtain ⟨hMB, hMBeq⟩ := integral_mehlerKernel_restrict hρ hB
  obtain ⟨hMA, hMAeq⟩ := integral_mehlerKernel_restrict hρ hA
  have hprod : (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)).map (Prod.map T T) =
      (κ * κ) • ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict A) := by
    rw [← Measure.map_prod_map _ _ hT hT, hmap, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul]
  have hMT : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ (T q.1) (T q.2)) (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)) := by
    have h := hMA.smul_measure (ENNReal.mul_ne_top hκ hκ)
    rw [← hprod] at h
    exact (integrable_map_measure h.aestronglyMeasurable (hT.prodMap hT).aemeasurable).1 h
  have hSA : ∫ q, mehlerKernel ρ (T q.1) (T q.2)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B) =
      κ.toReal ^ 2 * noiseStability ρ A := by
    have h := integral_map (μ := ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)) (hT.prodMap hT).aemeasurable
      (measurable_mehlerKernel (n := n) ρ).aestronglyMeasurable
    rw [hprod, integral_smul_measure, hMAeq, smul_eq_mul, ENNReal.toReal_mul, ← sq] at h
    exact h.symm
  have hpt : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      mehlerKernel ρ q.1 q.2 * exp c * (1 + g q / k - c) ≤ mehlerKernel ρ (T q.1) (T q.2) :=
    fun q ↦ by
      have e : mehlerKernel ρ (T q.1) (T q.2) = mehlerKernel ρ q.1 q.2 * exp (g q / k) := by
        rw [hg, hk]
        exact mehlerKernel_eq_mul_exp hρ q.1 q.2 (T q.1) (T q.2)
      have h1 := add_one_le_exp (g q / k - c)
      have h2 : exp c * (g q / k - c + 1) ≤ exp (g q / k) := by
        calc exp c * (g q / k - c + 1) ≤ exp c * exp (g q / k - c) :=
              mul_le_mul_of_nonneg_left h1 (exp_pos c).le
          _ = exp (g q / k) := by rw [← exp_add]; ring_nf
      have h3 := mul_le_mul_of_nonneg_left h2 (mehlerKernel_pos hρ q.1 q.2).le
      rw [e]
      calc mehlerKernel ρ q.1 q.2 * exp c * (1 + g q / k - c)
          = mehlerKernel ρ q.1 q.2 * (exp c * (g q / k - c + 1)) := by ring
        _ ≤ mehlerKernel ρ q.1 q.2 * exp (g q / k) := h3
  have e2 : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      mehlerKernel ρ q.1 q.2 * exp c * (1 + g q / k - c) =
        mehlerKernel ρ q.1 q.2 * (exp c * (1 - c)) + g q * mehlerKernel ρ q.1 q.2 * (exp c / k) :=
    fun q ↦ by ring
  have hL : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mehlerKernel ρ q.1 q.2 * exp c * (1 + g q / k - c))
      (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)) := by
    have h : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        mehlerKernel ρ q.1 q.2 * (exp c * (1 - c)) + g q * mehlerKernel ρ q.1 q.2 * (exp c / k))
        (((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B)) :=
      (hMB.mul_const _).add (hgM.mul_const _)
    exact h.congr (ae_of_all _ fun q ↦ (e2 q).symm)
  have hcS : c * noiseStability ρ B = I / k := by
    rw [hc]
    exact div_mul_cancel₀ _ hB0.ne'
  have hLeq : ∫ q, mehlerKernel ρ q.1 q.2 * exp c * (1 + g q / k - c)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).restrict B) =
      noiseStability ρ B * exp c := by
    rw [integral_congr_ae (ae_of_all _ e2), integral_add (hMB.mul_const _) (hgM.mul_const _),
      integral_mul_const, integral_mul_const, hMBeq, hIeq]
    linear_combination (-exp c) * hcS
  rw [← hSA, ← hLeq]
  exact integral_mono hL hMT hpt

theorem correlatedQuadraticForm_add_sub (ρ : ℝ) (x y s t : EuclideanSpace ℝ (Fin n)) :
    correlatedQuadraticForm ρ (x + s) (y + t) - correlatedQuadraticForm ρ x y =
      ρ ^ 2 * (2 * ⟪x, s⟫ + ‖s‖ ^ 2) + ρ ^ 2 * (2 * ⟪y, t⟫ + ‖t‖ ^ 2) -
        2 * ρ * (⟪x, t⟫ + ⟪s, y⟫ + ⟪s, t⟫) := by
  unfold correlatedQuadraticForm
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right]
  ring

theorem integrable_norm_sq_stdGaussian :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine (integrable_one_add_norm_pow (n := n) 2).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg x]

theorem integrable_inner_of_integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (hg2 : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ ⟪f a, g a⟫) μ := by
  refine (hf2.add hg2).mono' (hf.inner hg).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_real_inner_le_norm (f a) (g a)
  have h2 := norm_nonneg (f a)
  have h3 := norm_nonneg (g a)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f a‖ - ‖g a‖)]

theorem integrable_comp_snd_stdGaussian {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ g p.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have h : ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n)))).map Prod.snd =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [Measure.map_snd_prod]
    simp
  rw [← h] at hg
  exact hg.comp_measurable measurable_snd

theorem integral_inner_snd_eq_zero {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hSm : Measurable S)
    (hS : Integrable (fun z ↦ ‖S z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪S p.1, p.2⟫)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ⟪S p.1, p.2⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      0 := by
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪S p.1, p.2⟫)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
    integrable_inner_of_integrable_norm_sq (hSm.comp measurable_fst) measurable_snd
      (integrable_comp_fst_stdGaussian hS)
      (integrable_comp_snd_stdGaussian integrable_norm_sq_stdGaussian)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp only [B0070.integral_inner_stdGaussian, integral_zero]

theorem integral_correlated_swap {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    {G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable G) :
    ∫ p, G (ρ • p.1 + √(1 - ρ ^ 2) • p.2, p.1) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) =
    ∫ p, G (p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := integral_correlated_eq hρ (hG.comp measurable_swap)
  have h2 := integral_correlated_eq hρ hG
  have h3 := integral_prod_swap (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (ν := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ G q * mehlerKernel ρ q.2 q.1)
  simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] at h1 h3
  rw [h1, h3, h2]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  show G q * mehlerKernel ρ q.2 q.1 = G q * mehlerKernel ρ q.1 q.2
  rw [mehlerKernel_comm]

theorem integral_mul_comp_correlated_le_sq {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgm : Measurable g)
    (hg : Integrable (fun x ↦ g x ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) {ρ : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ p, g p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (∫ x, g x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 +
        |ρ| * (∫ x, g x ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
          (∫ x, g x ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set m := ∫ x, g x ∂γ with hm
  have hg1 : Integrable g γ := ((integrable_const 1).add hg).mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      simp only [Pi.add_apply]
      nlinarith [sq_abs (g x), abs_nonneg (g x), sq_nonneg (|g x| - 1)])
  have hfm : Measurable fun x ↦ g x - m := hgm.sub measurable_const
  have hf2 : Integrable (fun x ↦ (g x - m) ^ 2) γ := by
    refine ((hg.sub (hg1.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hf0 : ∫ x, (g x - m) ∂γ = 0 := by
    rw [integral_sub hg1 (integrable_const m), integral_const]
    simp [m]
  have key := integral_mul_comp_correlated_le hfm hf2 hf0 hρ
  have hA := integrable_mul_comp_correlated hgm hgm hg hg hρ
  have hB := (integrable_comp_correlated hg1 hρ).const_mul m
  have hC := (integrable_comp_fst_stdGaussian hg1).const_mul m
  have hAB : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) - m * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
      (γ.prod γ) := hA.sub hB
  have hCc : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      m * g p.1 - m ^ 2) (γ.prod γ) := hC.sub (integrable_const _)
  have e1 : ∫ p, (g p.1 - m) * (g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) - m) ∂(γ.prod γ) =
      ∫ p, g p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) ∂(γ.prod γ) - m ^ 2 := by
    have h : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (g p.1 - m) * (g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) - m) =
          (g p.1 * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2) - m * g (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) -
            (m * g p.1 - m ^ 2) := fun p ↦ by ring
    rw [integral_congr_ae (ae_of_all _ h), integral_sub hAB hCc,
      integral_sub hA hB, integral_sub hC (integrable_const _), integral_const_mul,
      integral_const_mul, integral_comp_correlated hgm hρ, integral_comp_fst_stdGaussian hgm,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hD : Integrable (fun x ↦ g x ^ 2 - 2 * m * g x) γ := hg.sub (hg1.const_mul _)
  have e2 : ∫ x, (g x - m) ^ 2 ∂γ = ∫ x, g x ^ 2 ∂γ - m ^ 2 := by
    have h : ∀ x, (g x - m) ^ 2 = (g x ^ 2 - 2 * m * g x) + m ^ 2 := fun x ↦ by ring
    rw [integral_congr_ae (ae_of_all _ h), integral_add hD (integrable_const _),
      integral_sub hg (hg1.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [e1, e2] at key
  linarith

theorem inner_eq_sum_mul (v w : EuclideanSpace ℝ (Fin n)) : ⟪v, w⟫ = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.inner_apply]

theorem norm_sq_eq_sum_sq (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem integral_correlatedQuadraticForm_sub_add_ge {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    {S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hSm : Measurable S)
    (hS : Integrable (fun z ↦ ‖S z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (p.1 + S p.1)
          (ρ • p.1 + √(1 - ρ ^ 2) • p.2 + S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
    -(4 * ρ ^ 2 * ∫ z, ‖S z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) -
        2 * |ρ| * (1 - |ρ|) * ∑ i, (∫ z, S z i ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      ∫ p, (correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (p.1 + S p.1)
          (ρ • p.1 + √(1 - ρ ^ 2) • p.2 + S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le.trans zero_le_one⟩
  have hρO : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ.1, hρ.2.trans zero_lt_one⟩
  have hYm : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ρ • p.1 + √(1 - ρ ^ 2) • p.2 := by fun_prop
  have hx2 := integrable_norm_sq_stdGaussian (n := n)
  have hX2 := integrable_comp_fst_stdGaussian hx2
  have hY2 := integrable_comp_correlated hx2 hρI
  have hSX2 := integrable_comp_fst_stdGaussian hS
  have hSY2 := integrable_comp_correlated hS hρI
  have hSX : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ S p.1 :=
    hSm.comp measurable_fst
  have hSY : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      S (ρ • p.1 + √(1 - ρ ^ 2) • p.2) := hSm.comp hYm
  have hxS : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, S x⟫ := measurable_id.inner hSm
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ x, ⟪x, S x⟫ ∂γ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ z, ‖S z‖ ^ 2 ∂γ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, (∫ z, S z i ∂γ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ⟪p.1, S p.1⟫ := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ⟪ρ • p.1 + √(1 - ρ ^ 2) • p.2, S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)⟫ :=
    ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ‖S p.1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ‖S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ⟪S p.1, ρ • p.1 + √(1 - ρ ^ 2) • p.2⟫ := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ⟪p.1, S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)⟫ := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      f = fun p ↦ ⟪S p.1, S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)⟫ := ⟨_, rfl⟩
  have i1 : Integrable T1 (γ.prod γ) := by
    rw [hT1]; exact integrable_inner_of_integrable_norm_sq measurable_fst hSX hX2 hSX2
  have i2 : Integrable T2 (γ.prod γ) := by
    rw [hT2]; exact integrable_inner_of_integrable_norm_sq hYm hSY hY2 hSY2
  have i3 : Integrable T3 (γ.prod γ) := by rw [hT3]; exact hSX2
  have i4 : Integrable T4 (γ.prod γ) := by rw [hT4]; exact hSY2
  have i5 : Integrable T5 (γ.prod γ) := by
    rw [hT5]; exact integrable_inner_of_integrable_norm_sq hSX hYm hSX2 hY2
  have i6 : Integrable T6 (γ.prod γ) := by
    rw [hT6]; exact integrable_inner_of_integrable_norm_sq measurable_fst hSY hX2 hSY2
  have i7 : Integrable T7 (γ.prod γ) := by
    rw [hT7]; exact integrable_inner_of_integrable_norm_sq hSX hSY hSX2 hSY2
  have I1 : ∫ p, T1 p ∂(γ.prod γ) = a := by
    simp only [hT1, ha]; exact integral_comp_fst_stdGaussian hxS
  have I2 : ∫ p, T2 p ∂(γ.prod γ) = a := by
    simp only [hT2, ha]; exact integral_comp_correlated hxS hρI
  have I3 : ∫ p, T3 p ∂(γ.prod γ) = N := by
    simp only [hT3, hN]; exact integral_comp_fst_stdGaussian (hSm.norm.pow_const 2)
  have I4 : ∫ p, T4 p ∂(γ.prod γ) = N := by
    simp only [hT4, hN]; exact integral_comp_correlated (hSm.norm.pow_const 2) hρI
  have I5 : ∫ p, T5 p ∂(γ.prod γ) = ρ * a := by
    obtain ⟨j0, J0⟩ := integral_inner_snd_eq_zero hSm hS
    have h : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        T5 p = ρ * T1 p + √(1 - ρ ^ 2) * ⟪S p.1, p.2⟫ := fun p ↦ by
      simp only [hT5, hT1]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm p.1 (S p.1)]
    rw [integral_congr_ae (ae_of_all _ h), integral_add (i1.const_mul ρ) (j0.const_mul _),
      integral_const_mul, integral_const_mul, I1, J0, mul_zero, add_zero]
  have I6 : ∫ p, T6 p ∂(γ.prod γ) = ρ * a := by
    have hG : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪q.2, S q.1⟫ := measurable_snd.inner (hSm.comp measurable_fst)
    have hsw := integral_correlated_swap hρO hG
    simp only [hT6]
    rw [hsw, ← I5]
    simp only [hT5]
    exact integral_congr_ae (ae_of_all _ fun p ↦ real_inner_comm _ _)
  have hci : ∀ i, Measurable fun z ↦ S z i := fun i ↦ by fun_prop
  have hci2 : ∀ i, Integrable (fun z ↦ S z i ^ 2) γ := fun i ↦
    hS.mono' ((hci i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have h := PiLp.norm_apply_le (S z) i
      rw [Real.norm_eq_abs] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (S z i), sq_abs (S z i)])
  have I7 : ∫ p, T7 p ∂(γ.prod γ) ≤ M + |ρ| * (N - M) := by
    have h : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        T7 p = ∑ i, S p.1 i * S (ρ • p.1 + √(1 - ρ ^ 2) • p.2) i := fun p ↦ by
      simp only [hT7]; exact inner_eq_sum_mul _ _
    rw [integral_congr_ae (ae_of_all _ h), integral_finsetSum _ (fun i _ ↦
      integrable_mul_comp_correlated (hci i) (hci i) (hci2 i) (hci2 i) hρI)]
    have hNs : N = ∑ i, ∫ z, S z i ^ 2 ∂γ := by
      rw [hN, ← integral_finsetSum _ (fun i _ ↦ hci2 i)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ norm_sq_eq_sum_sq _)
    calc ∑ i, ∫ p, S p.1 i * S (ρ • p.1 + √(1 - ρ ^ 2) • p.2) i ∂(γ.prod γ)
        ≤ ∑ i, ((∫ z, S z i ∂γ) ^ 2 + |ρ| * (∫ z, S z i ^ 2 ∂γ - (∫ z, S z i ∂γ) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ integral_mul_comp_correlated_le_sq (hci i) (hci2 i) hρI
      _ = M + |ρ| * (N - M) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hM, hNs]
  have hpt : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (p.1 + S p.1)
          (ρ • p.1 + √(1 - ρ ^ 2) • p.2 + S (ρ • p.1 + √(1 - ρ ^ 2) • p.2)) =
      -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p + -(2 * ρ ^ 2) * T2 p + -(ρ ^ 2) * T4 p +
        2 * ρ * T6 p + 2 * ρ * T5 p + 2 * ρ * T7 p := fun p ↦ by
    have h := correlatedQuadraticForm_add_sub ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) (S p.1)
      (S (ρ • p.1 + √(1 - ρ ^ 2) • p.2))
    simp only [hT1, hT2, hT3, hT4, hT5, hT6, hT7]
    linear_combination (-1 : ℝ) * h
  have j2 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p) (γ.prod γ) :=
    (i1.const_mul _).add (i3.const_mul _)
  have j3 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p +
      -(2 * ρ ^ 2) * T2 p) (γ.prod γ) := j2.add (i2.const_mul _)
  have j4 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p +
      -(2 * ρ ^ 2) * T2 p + -(ρ ^ 2) * T4 p) (γ.prod γ) := j3.add (i4.const_mul _)
  have j5 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p +
      -(2 * ρ ^ 2) * T2 p + -(ρ ^ 2) * T4 p + 2 * ρ * T6 p) (γ.prod γ) := j4.add (i6.const_mul _)
  have j6 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p +
      -(2 * ρ ^ 2) * T2 p + -(ρ ^ 2) * T4 p + 2 * ρ * T6 p + 2 * ρ * T5 p) (γ.prod γ) :=
    j5.add (i5.const_mul _)
  have j7 : Integrable (fun p ↦ -(2 * ρ ^ 2) * T1 p + -(ρ ^ 2) * T3 p +
      -(2 * ρ ^ 2) * T2 p + -(ρ ^ 2) * T4 p + 2 * ρ * T6 p + 2 * ρ * T5 p + 2 * ρ * T7 p)
      (γ.prod γ) := j6.add (i7.const_mul _)
  refine ⟨j7.congr (ae_of_all _ fun p ↦ (hpt p).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add j6 (i7.const_mul _),
    integral_add j5 (i5.const_mul _), integral_add j4 (i6.const_mul _),
    integral_add j3 (i4.const_mul _), integral_add j2 (i2.const_mul _),
    integral_add (i1.const_mul _) (i3.const_mul _)]
  simp only [integral_const_mul, I1, I2, I3, I4, I5, I6]
  rw [← hN, ← hM, abs_of_neg hρ.2]
  have h7 := mul_le_mul_of_nonpos_left I7 (by linarith [hρ.2] : 2 * ρ ≤ 0)
  rw [abs_of_neg hρ.2] at h7
  nlinarith [h7]

theorem integral_correlatedQuadraticForm_sub_ge {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 0)
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hR : Measurable R)
    (hS : Integrable (fun z ↦ ‖R z - z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (R p.1) (R (ρ • p.1 + √(1 - ρ ^ 2) • p.2)))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
    -(4 * ρ ^ 2 * ∫ z, ‖R z - z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) -
        2 * |ρ| * (1 - |ρ|) *
          ∑ i, (∫ z, (R z - z) i ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      ∫ p, (correlatedQuadraticForm ρ p.1 (ρ • p.1 + √(1 - ρ ^ 2) • p.2) -
        correlatedQuadraticForm ρ (R p.1) (R (ρ • p.1 + √(1 - ρ ^ 2) • p.2)))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h := integral_correlatedQuadraticForm_sub_add_ge hρ (S := fun z ↦ R z - z)
    (hR.sub measurable_id) hS
  simp only [add_sub_cancel] at h
  exact h

end B0124
