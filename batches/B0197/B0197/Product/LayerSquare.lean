module

public import B0197.Product.LayerEstimates
public import B0197.Embedding.GradientContinuity

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped Pointwise

noncomputable section

variable {k : ℕ}

instance measurableInv_heis : MeasurableInv (Heis k) := ⟨continuous_inv_heis.measurable⟩

theorem chart_eq_inv_chart (r : ℝ) (ζ z : Heis k) : chart r ζ z = (chart r z ζ)⁻¹ := by
  rw [chart, chart, ← dilation_inv, mul_inv_rev, inv_inv]

theorem continuous_chart_prod (r : ℝ) :
    Continuous fun q : Heis k × Heis k => chart r q.1 q.2 :=
  (continuous_dilation r⁻¹).comp (continuous_mul_heis.comp
    ((continuous_inv_heis.comp continuous_snd).prodMk continuous_fst))

theorem measurable_chart_prod (r : ℝ) :
    Measurable fun q : Heis k × Heis k => chart r q.1 q.2 :=
  (coordMeasurableEquiv k).symm.measurable.comp
    ((contDiff_coord_chart (k := k) r).continuous.measurable.comp
    ((coordMeasurableEquiv k).measurable.prodMap (coordMeasurableEquiv k).measurable))

theorem volume_setOf_chart_mem {r : ℝ} (hr : 0 < r) (z : Heis k) {S : Set (Heis k)}
    (hS : MeasurableSet S) :
    volume {ζ : Heis k | chart r ζ z ∈ S} = ENNReal.ofReal (r ^ (2 * k + 2)) * volume S := by
  have e : {ζ : Heis k | chart r ζ z ∈ S} = chart r z ⁻¹' S⁻¹ := by
    ext ζ
    show chart r ζ z ∈ S ↔ (chart r z ζ)⁻¹ ∈ S
    rw [chart_eq_inv_chart]
  rw [e, volume_preimage_chart hr z hS.inv, Measure.measure_inv]

theorem integral_indicator_chart_left {r : ℝ} (hr : 0 < r) (z : Heis k) {S : Set (Heis k)}
    (hS : MeasurableSet S) :
    ∫ ζ, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) = r ^ (2 * k + 2) * volume.real S := by
  have hm : MeasurableSet {ζ : Heis k | chart r ζ z ∈ S} :=
    (continuous_chart_left r z).measurable hS
  have e : (fun ζ => S.indicator (fun _ => (1 : ℝ)) (chart r ζ z)) =
      {ζ : Heis k | chart r ζ z ∈ S}.indicator 1 := by
    funext ζ
    by_cases h : chart r ζ z ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ζ ∈ {ζ | chart r ζ z ∈ S} from h),
        Pi.one_apply]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show ζ ∉ {ζ | chart r ζ z ∈ S} from h)]
  rw [e, integral_indicator_one hm, measureReal_def, volume_setOf_chart_mem hr z hS,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

theorem sq_integral_indicator_chart_le {r : ℝ} (hr : 0 < r) (ζ : Heis k) {S : Set (Heis k)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    (∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * |b z|) ^ 2 ≤
      r ^ (2 * k + 2) * volume.real S *
        ∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2 := by
  rw [indicator_chart_mul_abs_eq, integral_indicator ((measurable_chart r ζ) hS)]
  have hT := volume_preimage_chart_ne_top hr ζ hS hSf
  have h1 := sq_setIntegral_abs_le hT (Lp.aestronglyMeasurable b).restrict
    (Lp.memLp b).integrable_sq.integrableOn
  have h3 : volume.real (chart r ζ ⁻¹' S) = r ^ (2 * k + 2) * volume.real S := by
    rw [measureReal_def, measureReal_def, volume_preimage_chart hr ζ hS, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h4 : ∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2 =
      ∫ z in chart r ζ ⁻¹' S, b z ^ 2 := by
    rw [← integral_indicator ((measurable_chart r ζ) hS)]
    congr 1
    funext z
    by_cases h : chart r ζ z ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ chart r ζ ⁻¹' S from h),
        one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show z ∉ chart r ζ ⁻¹' S from h),
        zero_mul]
  rw [h4, ← h3]
  exact h1

theorem integral_indicator_chart_sq_left {r : ℝ} (hr : 0 < r) {S : Set (Heis k)}
    (hS : MeasurableSet S) (b : Lp ℝ 2 (volume : Measure (Heis k))) (z : Heis k) :
    ∫ ζ, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2 =
      r ^ (2 * k + 2) * volume.real S * b z ^ 2 := by
  rw [integral_mul_const, integral_indicator_chart_left hr z hS]

theorem integrable_indicator_chart_sq {r : ℝ} (hr : 0 < r) {S : Set (Heis k)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    Integrable (Function.uncurry fun ζ z : Heis k =>
      S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2)
      ((volume : Measure (Heis k)).prod volume) := by
  have hHm : StronglyMeasurable (Function.uncurry fun ζ z : Heis k =>
      S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    exact (((measurable_const.indicator hS).comp (measurable_chart_prod r))).mul
      (((Lp.stronglyMeasurable b).measurable.comp measurable_snd).pow_const 2)
  refine (integrable_prod_iff' hHm.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => ?_, ?_⟩
  · have hm : MeasurableSet {ζ : Heis k | chart r ζ z ∈ S} :=
      (continuous_chart_left r z).measurable hS
    have hfin : volume {ζ : Heis k | chart r ζ z ∈ S} ≠ ⊤ := by
      rw [volume_setOf_chart_mem hr z hS]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf
    have e : (fun ζ => (Function.uncurry fun ζ z : Heis k =>
        S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2) (ζ, z)) =
        {ζ : Heis k | chart r ζ z ∈ S}.indicator fun _ => b z ^ 2 := by
      funext ζ
      simp only [Function.uncurry_apply_pair]
      by_cases h : chart r ζ z ∈ S
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (show ζ ∈ {ζ | chart r ζ z ∈ S} from h), one_mul]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show ζ ∉ {ζ | chart r ζ z ∈ S} from h), zero_mul]
    rw [e]
    exact (integrableOn_const hfin).integrable_indicator hm
  · have e : (fun z => ∫ ζ, ‖(Function.uncurry fun ζ z : Heis k =>
        S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2) (ζ, z)‖) =
        fun z => r ^ (2 * k + 2) * volume.real S * b z ^ 2 := by
      funext z
      have e2 : (fun ζ => ‖(Function.uncurry fun ζ z : Heis k =>
          S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2) (ζ, z)‖) =
          fun ζ => S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2 := by
        funext ζ
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
      rw [e2, integral_indicator_chart_sq_left hr hS b z]
    rw [e]
    exact (Lp.memLp b).integrable_sq.const_mul _

theorem integral_sq_integral_indicator_chart_le {r : ℝ} (hr : 0 < r) {S : Set (Heis k)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ∫ ζ, (∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * |b z|) ^ 2 ≤
      (r ^ (2 * k + 2) * volume.real S) ^ 2 * ‖b‖ ^ 2 := by
  have hHint := integrable_indicator_chart_sq hr hS hSf b
  have hswap := integral_integral_swap hHint
  calc ∫ ζ, (∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * |b z|) ^ 2 ≤
        ∫ ζ, r ^ (2 * k + 2) * volume.real S *
          ∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * b z ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (hHint.integral_prod_left.const_mul _)
          (ae_of_all _ fun ζ => sq_integral_indicator_chart_le hr ζ hS hSf b)
    _ = r ^ (2 * k + 2) * volume.real S *
          ∫ z, r ^ (2 * k + 2) * volume.real S * b z ^ 2 := by
        rw [integral_const_mul, hswap]
        simp_rw [integral_indicator_chart_sq_left hr hS b]
    _ = (r ^ (2 * k + 2) * volume.real S) ^ 2 * ‖b‖ ^ 2 := by
        rw [integral_const_mul, integral_sq_eq_norm_sq]
        ring

theorem stronglyMeasurable_integral_indicator_chart (r : ℝ) {S : Set (Heis k)}
    (hS : MeasurableSet S) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    StronglyMeasurable fun ζ => ∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * |b z| := by
  have hm : StronglyMeasurable fun q : Heis k × Heis k =>
      S.indicator (fun _ => (1 : ℝ)) (chart r q.1 q.2) * |b q.2| := by
    refine Measurable.stronglyMeasurable ?_
    exact (((measurable_const.indicator hS).comp (measurable_chart_prod r))).mul
      (continuous_abs.measurable.comp ((Lp.stronglyMeasurable b).measurable.comp measurable_snd))
  exact hm.integral_prod_right'

theorem integrable_sq_integral_indicator_chart {r : ℝ} (hr : 0 < r) {S : Set (Heis k)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    Integrable fun ζ => (∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r ζ z) * |b z|) ^ 2 := by
  refine Integrable.mono' ((integrable_indicator_chart_sq hr hS hSf b).integral_prod_left.const_mul
    (r ^ (2 * k + 2) * volume.real S))
    ((stronglyMeasurable_integral_indicator_chart r hS b).aestronglyMeasurable.pow 2)
    (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_indicator_chart_le hr ζ hS hSf b

end

end B0197
