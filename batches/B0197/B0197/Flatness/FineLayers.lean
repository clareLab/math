module

public import B0197.Flatness.MiddleLayers
public import B0197.Profile.Recenter

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem map_coordinateMap_symm (z : Heis k) (m : ℤ) :
    Measure.map (coordinateMap z m).symm volume =
      ENNReal.ofReal ((((2 : ℝ) ^ m) ^ (2 * k + 2))⁻¹) • volume := by
  have h1 : ((coordinateMap z m).symm : Heis k → Heis k) =
      (fun u => z * u) ∘ dilation ((2 : ℝ) ^ m) := by
    funext y
    exact coordinateMap_symm_apply z m y
  have hmul : Measurable fun u : Heis k => z * u :=
    (continuous_mul_heis.comp (continuous_const.prodMk continuous_id)).measurable
  rw [h1, ← Measure.map_map hmul (continuous_dilation _).measurable,
    map_dilation (zpow_pos two_pos m), Measure.map_smul, map_mul_left_eq_self]
  exact hmul.aemeasurable

theorem integral_comp_coordinateMap_symm (z : Heis k) (m : ℤ) (G : Heis k → ℝ) :
    ∫ y, G ((coordinateMap z m).symm y) = (((2 : ℝ) ^ m) ^ (2 * k + 2))⁻¹ * ∫ x, G x := by
  have hs := zpow_pos (two_pos : (0 : ℝ) < 2) m
  rw [← (coordinateMap z m).symm.measurableEmbedding.integral_map, map_coordinateMap_symm,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

variable [Fact (0 < k)]

theorem mem_closedBall_iff_coordinateMap_symm (hk : 0 < k) (z : Heis k) (m : ℤ) (R : ℝ)
    (y : Heis k) : y ∈ closedBall (1 : Heis k) R ↔
      (coordinateMap z m).symm y ∈ closedBall z (R * 2 ^ m) := by
  have hs := zpow_pos (two_pos : (0 : ℝ) < 2) m
  rw [mem_closedBall, mem_closedBall, dist_eq_heisDist, dist_eq_heisDist, coordinateMap_symm_apply,
    heisDist_comm, heisDist_comm _ z]
  have e : heisDist z (z * dilation ((2 : ℝ) ^ m) y) = 2 ^ m * heisDist 1 y := by
    rw [← heisDist_one_dilation_eq hk hs, ← heisDist_mul_left z 1, mul_one]
  rw [e, mul_comm R]
  exact (mul_le_mul_iff_right₀ hs).symm

theorem setIntegral_abs_layerComponent_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))) (z : Heis k) (m : ℤ)
      (R : ℝ), 0 < R →
      ∫ y in closedBall (1 : Heis k) R, |layerComponent i p b ((coordinateMap z m).symm y)| ≤
        C * R ^ (k + 1) * (scale i / 2 ^ m) ^ (k + 1) * ‖b‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := layerComponent_sq_bound hk p
  set V₁ := volume.real (closedBall (1 : Heis k) 1)
  refine ⟨√(V₁ * C₂), by positivity, fun i b z m R hR => ?_⟩
  have hs := zpow_pos (two_pos : (0 : ℝ) < 2) m
  set s : ℝ := 2 ^ m with hsdef
  set S := closedBall z (R * s)
  set f : Heis k → ℝ := fun x => |layerComponent i p b x|
  have e : ∫ y in closedBall (1 : Heis k) R, f ((coordinateMap z m).symm y) =
      ∫ y, S.indicator f ((coordinateMap z m).symm y) := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1
    funext y
    by_cases hy : y ∈ closedBall (1 : Heis k) R
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
        ((mem_closedBall_iff_coordinateMap_symm hk z m R y).1 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (mt (mem_closedBall_iff_coordinateMap_symm hk z m R y).2 hy)]
  show ∫ y in closedBall (1 : Heis k) R, f ((coordinateMap z m).symm y) ≤ _
  rw [e, integral_comp_coordinateMap_symm, integral_indicator measurableSet_closedBall]
  obtain ⟨hint, hle⟩ := hC₂ i b
  have hSf : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hsq := sq_setIntegral_abs_le hSf
    (continuous_layerComponent hk i p b).aestronglyMeasurable hint.integrableOn
  have hvol : volume.real S = (R * s) ^ (2 * k + 2) * V₁ := by
    rw [measureReal_def, volume_closedBall_eq (by positivity) z, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have h2 : ∫ x in S, layerComponent i p b x ^ 2 ≤ C₂ * scale i ^ (2 * k + 2) * ‖b‖ ^ 2 :=
    (setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)).trans hle
  have hsi := scale_pos i
  have h3 : (∫ x in S, f x) ^ 2 ≤
      ((R * s) ^ (k + 1) * scale i ^ (k + 1) * √(V₁ * C₂) * ‖b‖) ^ 2 := by
    calc (∫ x in S, f x) ^ 2 ≤ volume.real S * ∫ x in S, layerComponent i p b x ^ 2 := hsq
      _ ≤ (R * s) ^ (2 * k + 2) * V₁ * (C₂ * scale i ^ (2 * k + 2) * ‖b‖ ^ 2) := by
          rw [hvol]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          have hsq2 : √(V₁ * C₂) ^ 2 = V₁ * C₂ := Real.sq_sqrt (by positivity)
          rw [show ((R * s) ^ (k + 1) * scale i ^ (k + 1) * √(V₁ * C₂) * ‖b‖) ^ 2 =
            ((R * s) ^ (k + 1)) ^ 2 * (scale i ^ (k + 1)) ^ 2 * √(V₁ * C₂) ^ 2 * ‖b‖ ^ 2 by ring,
            hsq2, ← pow_mul, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring]
          ring
  have h4 : ∫ x in S, f x ≤ (R * s) ^ (k + 1) * scale i ^ (k + 1) * √(V₁ * C₂) * ‖b‖ :=
    (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have hA : s ^ (2 * k + 2) = s ^ (k + 1) * s ^ (k + 1) := by
    rw [← pow_add]
    ring_nf
  calc (s ^ (2 * k + 2))⁻¹ * ∫ x in S, f x ≤
        (s ^ (2 * k + 2))⁻¹ * ((R * s) ^ (k + 1) * scale i ^ (k + 1) * √(V₁ * C₂) * ‖b‖) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = √(V₁ * C₂) * R ^ (k + 1) * (scale i / s) ^ (k + 1) * ‖b‖ := by
        rw [hA, div_pow, mul_pow]
        have := pow_pos hs (k + 1)
        field_simp

theorem setIntegral_abs_fine_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test k, a ∈ testBall k → ∀ (z : Heis k) (m : ℤ) (J : ℕ) (R : ℝ),
      0 < R → ∫ y in closedBall (1 : Heis k) R, |∑ i ∈ a.support with -m + J < i,
        layerComponent i p (a i) ((coordinateMap z m).symm y)| ≤
          C * R ^ (k + 1) * (2 : ℝ) ^ (-(J : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := setIntegral_abs_layerComponent_le hk p
  refine ⟨C, hC0, fun a ha z m J R hR => ?_⟩
  have hai := norm_le_one_of_mem_testBall hk ha
  have hs := zpow_pos (two_pos : (0 : ℝ) < 2) m
  have hint : ∀ i, IntegrableOn
      (fun y => |layerComponent i p (a i) ((coordinateMap z m).symm y)|)
      (closedBall (1 : Heis k) R) := fun i =>
    (((continuous_layerComponent hk i p (a i)).comp
      (coordinateMap z m).symm.continuous).abs).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  calc ∫ y in closedBall (1 : Heis k) R, |∑ i ∈ a.support with -m + J < i,
        layerComponent i p (a i) ((coordinateMap z m).symm y)| ≤
        ∫ y in closedBall (1 : Heis k) R, ∑ i ∈ a.support with -m + J < i,
          |layerComponent i p (a i) ((coordinateMap z m).symm y)| :=
        integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
          (integrable_finsetSum _ fun i _ => hint i)
          (ae_of_all _ fun y => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ a.support with -m + J < i, ∫ y in closedBall (1 : Heis k) R,
          |layerComponent i p (a i) ((coordinateMap z m).symm y)| :=
        integral_finsetSum _ fun i _ => hint i
    _ ≤ ∑ i ∈ a.support with -m + J < i, C * R ^ (k + 1) * (scale i / 2 ^ m) := by
        refine Finset.sum_le_sum fun i hi => (hC i (a i) z m R hR).trans ?_
        have hmi : -m + J < i := (Finset.mem_filter.1 hi).2
        have hsi := scale_pos i
        have hr1 : scale i / 2 ^ m ≤ 1 := by
          rw [div_le_one hs, scale]
          exact zpow_le_zpow_right₀ one_le_two (by omega)
        have hr0 : 0 ≤ scale i / 2 ^ m := by positivity
        calc C * R ^ (k + 1) * (scale i / 2 ^ m) ^ (k + 1) * ‖a i‖ ≤
              C * R ^ (k + 1) * (scale i / 2 ^ m) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr0 hr1 (by omega))
                (by positivity)) (hai i) (norm_nonneg _) (by positivity)
          _ = C * R ^ (k + 1) * (scale i / 2 ^ m) := mul_one _
    _ = C * R ^ (k + 1) * (∑ i ∈ a.support with -m + J < i, scale i) / 2 ^ m := by
        rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    _ ≤ C * R ^ (k + 1) * scale (-m + J) / 2 ^ m := by
        gcongr
        exact sum_scale_gt_le a.support (-m + J)
    _ = C * R ^ (k + 1) * (2 : ℝ) ^ (-(J : ℤ)) := by
        rw [mul_div_assoc, scale, ← zpow_sub₀ two_ne_zero]
        congr 2
        ring

end

end B0197
