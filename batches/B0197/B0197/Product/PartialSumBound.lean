module

public import B0197.Product.PartialSums

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem norm_le_one_of_mem_testBall (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) (i : ℤ) :
    ‖a i‖ ≤ 1 := by
  obtain ⟨M, hM0, h1, -⟩ := (testBall_iff_gradient hk a).1 ha
  have h2 : ‖a i‖ ^ 2 ≤ testNormSq a := by
    by_cases hi : i ∈ a.support
    · exact Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) hi
    · rw [Finsupp.notMem_support_iff.1 hi, norm_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 := Real.abs_le_sqrt h2
  rw [abs_of_nonneg (norm_nonneg _)] at h3
  linarith

theorem abs_inner_gradientField_le (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (x : Heis k) :
    |inner ℝ (gradientField hk a x) (horizontalEquiv k p)| ≤ ‖horizontalEquiv k p‖ := by
  obtain ⟨M, hM0, h1, h2⟩ := (testBall_iff_gradient hk a).1 ha
  have hM1 : M ≤ 1 := by linarith [Real.sqrt_nonneg (testNormSq a)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [gradientField_apply]
  calc ‖horizontalGradient a x‖ * ‖horizontalEquiv k p‖ ≤ 1 * ‖horizontalEquiv k p‖ :=
        mul_le_mul_of_nonneg_right ((h2 x).trans hM1) (norm_nonneg _)
    _ = ‖horizontalEquiv k p‖ := one_mul _

theorem sum_scale_gt_le (J : Finset ℤ) (j : ℤ) : ∑ i ∈ J with j < i, scale i ≤ scale j := by
  set S := J.filter fun i => j < i
  have h1 : ∑ i ∈ S, scale i = ∑ n ∈ S.image (fun i => -i), (2 : ℝ) ^ n := by
    rw [Finset.sum_image fun a _ b _ hab => neg_injective hab]
    rfl
  have h2 : ∑ n ∈ S.image (fun i => -i), (2 : ℝ) ^ n ≤ 2 * 2 ^ (-(j + 1)) :=
    sum_zpow_two_le _ _ fun n hn => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
      have := (Finset.mem_filter.1 hi).2
      omega
  have h3 : (2 : ℝ) * 2 ^ (-(j + 1)) = scale j := by
    rw [scale, show -(j + 1) = -j + -1 by ring, zpow_add₀ two_ne_zero, zpow_neg_one]
    ring
  rw [h1]
  exact h2.trans h3.le

theorem rescaledPoint_zero (r : ℝ) (ζ : Heis k) : rescaledPoint r ζ 0 = ζ := by
  rw [rescaledPoint, show coordinatePoint (0 : CoordinateSpace k) = 1 from rfl, dilation_one,
    mul_one]

theorem continuous_layerComponent (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) : Continuous (layerComponent i p b) :=
  continuous_iff_coord.2 (contDiff_coordRep_layerComponent hk i p b).continuous

theorem layerComponent_sq_bound (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))),
      Integrable (fun x => layerComponent i p b x ^ 2) ∧
        ∫ x, layerComponent i p b x ^ 2 ≤ C * scale i ^ (2 * k + 2) * ‖b‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layerComponent_le hk p 0
  have : Fact (0 < k) := ⟨hk⟩
  have hL := measurableSet_layerSupport hk
  have hLf : volume (layerSupport k) ≠ ⊤ := (isCompact_layerSupport hk).measure_lt_top.ne
  set V := volume.real (layerSupport k)
  refine ⟨M ^ 2 * V ^ 2, by positivity, fun i b => ?_⟩
  have hs := scale_pos i
  set G : Heis k → ℝ := fun x =>
    ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) x z) * |b z|
  have hpt : ∀ x, layerComponent i p b x ^ 2 ≤ (M * (scale i)⁻¹ ^ (k + 1)) ^ 2 * G x ^ 2 := by
    intro x
    have h := hM i (scale i) x b 0 hs le_rfl (by rw [norm_zero]; exact zero_le_one)
    rw [norm_iteratedFDeriv_zero, rescaledPoint_zero, pow_zero, one_mul, Real.norm_eq_abs] at h
    rw [← mul_pow]
    have hG : 0 ≤ G x := integral_nonneg fun z =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
    have h' : |layerComponent i p b x| ≤ M * (scale i)⁻¹ ^ (k + 1) * G x := by
      rw [mul_assoc]
      exact h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hGi := integrable_sq_integral_indicator_chart hs hL hLf b
  have hint : Integrable (fun x => layerComponent i p b x ^ 2) := by
    refine Integrable.mono' (hGi.const_mul ((M * (scale i)⁻¹ ^ (k + 1)) ^ 2))
      ((continuous_layerComponent hk i p b).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hint, ?_⟩
  have h2 := integral_sq_integral_indicator_chart_le hs hL hLf b
  have e : (scale i)⁻¹ ^ (k + 1) * scale i ^ (2 * k + 2) = scale i ^ (k + 1) := by
    rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_ne_zero _ hs.ne')]
    ring
  calc ∫ x, layerComponent i p b x ^ 2 ≤ ∫ x, (M * (scale i)⁻¹ ^ (k + 1)) ^ 2 * G x ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hGi.const_mul _)
          (ae_of_all _ hpt)
    _ = (M * (scale i)⁻¹ ^ (k + 1)) ^ 2 * ∫ x, G x ^ 2 := integral_const_mul _ _
    _ ≤ (M * (scale i)⁻¹ ^ (k + 1)) ^ 2 * ((scale i ^ (2 * k + 2) * V) ^ 2 * ‖b‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = M ^ 2 * V ^ 2 * ((scale i)⁻¹ ^ (k + 1) * scale i ^ (2 * k + 2)) ^ 2 * ‖b‖ ^ 2 := by
        ring
    _ = M ^ 2 * V ^ 2 * scale i ^ (2 * k + 2) * ‖b‖ ^ 2 := by
        rw [e, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring]

theorem volume_closedBall_one_pos [Fact (0 < k)] :
    0 < volume.real (Metric.closedBall (1 : Heis k) 1) := by
  have hk : 0 < k := Fact.out
  refine ENNReal.toReal_pos ?_ (isCompact_closedBall_one 1).measure_lt_top.ne
  refine (lt_of_lt_of_le ?_ (measure_mono (s := coordMeasurableEquiv k ⁻¹'
    Metric.ball 0 (bumpRadius k)) fun g hg => ?_)).ne'
  · have : (volume : Measure ((Fin k → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure :=
      isAddHaarMeasure_horizontal
    have : (volume : Measure (((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    rw [measurePreserving_coord.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact Metric.measure_ball_pos _ _ bumpRadius_pos
  · have h1 := heisDist_lt_of_norm_coord_le hk (mem_ball_zero_iff.1 hg).le
    rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm]
    linarith

end

end B0197
