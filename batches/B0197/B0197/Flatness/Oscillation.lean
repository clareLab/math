module

public import B0197.Product.FactorBounds
public import B0197.Profile.CutOff

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem norm_iteratedFDeriv_partialComponent_le_ratio (hk : 0 < k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test k, (∀ i, ‖a i‖ ≤ 1) → ∀ (j : ℤ) (r : ℝ) (ζ : Heis k)
      (w : CoordinateSpace k), 0 < r → r ≤ scale j → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun w => partialComponent a p j (rescaledPoint r ζ w)) w‖ ≤
        C * (r / scale j) := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layer_le hk p m
  refine ⟨4 * M, by positivity, fun a ha j r ζ w hr hrj hw => ?_⟩
  have hs := scale_pos j
  simp only [partialComponent]
  rw [iteratedFDeriv_fun_sum_apply fun i _ =>
    ((contDiff_layerComponent_rescaled hk i p (a i) r ζ).contDiffAt
      ).of_le (natCast_le_infinity m)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ a.support with i ≤ j, ‖iteratedFDeriv ℝ m
        (fun w => layerComponent i p (a i) (rescaledPoint r ζ w)) w‖ ≤
        ∑ i ∈ a.support with i ≤ j, (scale i)⁻¹ * scale j * (M * (r / scale j)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := (Finset.mem_filter.1 hi).2
        have hle : scale j ≤ scale i := by
          rw [scale, scale]
          exact zpow_le_zpow_right₀ one_le_two (by linarith)
        have hsi := scale_pos i
        have hc0 : 0 ≤ (scale i)⁻¹ * r := by positivity
        have hc1 : (scale i)⁻¹ * r ≤ 1 := by
          rw [inv_mul_le_iff₀ hsi, mul_one]
          exact hrj.trans hle
        have h1 := hM i r ζ (a i) w hr (hrj.trans hle) hw
        have h2 : ((scale i)⁻¹ * r) ^ m * M * ‖a i‖ ≤ (scale i)⁻¹ * r * M * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one hc0 hc1 (by omega)) hM0)
            (ha i) (norm_nonneg _) (by positivity)
        have e : (scale i)⁻¹ * r * M * 1 = (scale i)⁻¹ * scale j * (M * (r / scale j)) := by
          field_simp
        linarith
    _ = (∑ i ∈ a.support with i ≤ j, (scale i)⁻¹ * scale j) * (M * (r / scale j)) := by
        rw [Finset.sum_mul]
    _ ≤ 4 * (M * (r / scale j)) :=
        mul_le_mul_of_nonneg_right (sum_scale_ratio_le _ j j le_rfl) (by positivity)
    _ = 4 * M * (r / scale j) := by ring

theorem abs_partialComponent_sub_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test k, (∀ i, ‖a i‖ ≤ 1) → ∀ (j : ℤ) (r : ℝ) (z x : Heis k),
      0 < r → r ≤ scale j → heisDist z x ≤ r →
      |partialComponent a p j x - partialComponent a p j z| ≤ C * (r / scale j) := by
  obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_partialComponent_le_ratio hk p (m := 1) le_rfl
  refine ⟨C, hC0, fun a ha j r z x hr hrj hzx => ?_⟩
  have hs := scale_pos j
  have hg := contDiff_partialComponent hk a p j r z
  have hw := norm_coordVector_chart_le hk hr hzx
  have hbound : ∀ w ∈ Metric.closedBall (0 : CoordinateSpace k) 1,
      ‖fderiv ℝ (fun w => partialComponent a p j (rescaledPoint r z w)) w‖ ≤
        C * (r / scale j) := by
    intro w hw'
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)
      (f := fderiv ℝ fun w => partialComponent a p j (rescaledPoint r z w)),
      norm_iteratedFDeriv_fderiv]
    exact hC a ha j r z w hr hrj (mem_closedBall_zero_iff.1 hw')
  have h := (convex_closedBall (0 : CoordinateSpace k) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (contDiff_infty_iff_fderiv.1 hg).1 w) hbound
    (Metric.mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 hw)
  simp only [sub_zero, rescaledPoint_zero, rescaledPoint_chart hr] at h
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hw)

theorem layerComponent_sq_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))) (ζ : Heis k),
      layerComponent i p b ζ ^ 2 ≤
        C * ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * b z ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layerComponent_le hk p 0
  have : Fact (0 < k) := ⟨hk⟩
  have hL := measurableSet_layerSupport hk
  have hLf : volume (layerSupport k) ≠ ⊤ := (isCompact_layerSupport hk).measure_lt_top.ne
  refine ⟨M ^ 2 * volume.real (layerSupport k), by positivity, fun i b ζ => ?_⟩
  have hs := scale_pos i
  have h1 := hM i (scale i) ζ b 0 hs le_rfl (by simp)
  rw [norm_iteratedFDeriv_zero, rescaledPoint_zero, pow_zero, one_mul, Real.norm_eq_abs] at h1
  have h2 := sq_integral_indicator_chart_le hs ζ hL hLf b
  set I := ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z|
  set E := ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * b z ^ 2
  have hI : 0 ≤ I := integral_nonneg fun z =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
  have h3 : layerComponent i p b ζ ^ 2 ≤ (M * ((scale i)⁻¹ ^ (k + 1) * I)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hp := pow_pos hs (2 * k + 2)
  calc layerComponent i p b ζ ^ 2 ≤ (M * ((scale i)⁻¹ ^ (k + 1) * I)) ^ 2 := h3
    _ = M ^ 2 * (scale i ^ (2 * k + 2))⁻¹ * I ^ 2 := by
        rw [show 2 * k + 2 = (k + 1) * 2 by ring, pow_mul]
        ring
    _ ≤ M ^ 2 * (scale i ^ (2 * k + 2))⁻¹ *
        (scale i ^ (2 * k + 2) * volume.real (layerSupport k) * E) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M ^ 2 * volume.real (layerSupport k) * E := by
        field_simp

end

end B0197
