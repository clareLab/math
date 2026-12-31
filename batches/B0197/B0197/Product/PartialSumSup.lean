module

public import B0197.Product.PartialSumBound

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem norm_coordVector_chart_le (hk : 0 < k) {r : ℝ} (hr : 0 < r) {x ζ : Heis k}
    (hx : heisDist ζ x ≤ r) : ‖coordVector (chart r x ζ)‖ ≤ 1 := by
  have h1 : heisDist 1 (chart r x ζ) ≤ 1 := by
    rw [heisDist_one_chart hk hr, inv_mul_le_iff₀ hr, mul_one]
    exact hx
  have h2 := norm_coord_le_of_heisDist_le hk h1
  rw [one_pow, max_self] at h2
  exact (norm_coordVector_le _).trans h2

theorem partialComponent_add_upper (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (x : Heis k) :
    inner ℝ (gradientField hk a x) (horizontalEquiv k p) =
      partialComponent a p j x + ∑ i ∈ a.support with ¬ i ≤ j, layerComponent i p (a i) x := by
  rw [inner_gradientField_eq_sum, partialComponent, Finset.sum_filter_add_sum_filter_not]

theorem abs_upper_le (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (x : Heis k) :
    |partialComponent a p j x| ≤ |inner ℝ (gradientField hk a x) (horizontalEquiv k p)| +
      ∑ i ∈ a.support with ¬ i ≤ j, |layerComponent i p (a i) x| := by
  rw [partialComponent_add_upper hk a p j x]
  have h := Finset.abs_sum_le_sum_abs (fun i => layerComponent i p (a i) x)
    (a.support.filter fun i => ¬ i ≤ j)
  have h3 := abs_add_le (partialComponent a p j x +
    ∑ i ∈ a.support with ¬ i ≤ j, layerComponent i p (a i) x)
    (-∑ i ∈ a.support with ¬ i ≤ j, layerComponent i p (a i) x)
  rw [add_neg_cancel_right, abs_neg] at h3
  linarith

theorem abs_partialComponent_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test k, a ∈ testBall k → ∀ (j : ℤ) (ζ : Heis k),
      |partialComponent a p j ζ| ≤ C := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_iteratedFDeriv_partialComponent_le hk p (m := 1) le_rfl
  obtain ⟨C₂, hC₂0, hC₂⟩ := layerComponent_sq_bound hk p
  set V₁ := volume.real (Metric.closedBall (1 : Heis k) 1)
  have hV₁ : 0 < V₁ := volume_closedBall_one_pos
  refine ⟨‖horizontalEquiv k p‖ + C₁ + √C₂ / √V₁, by positivity, fun a ha j ζ => ?_⟩
  have hai := norm_le_one_of_mem_testBall hk ha
  have hs := scale_pos j
  have hB : MeasurableSet (Metric.closedBall ζ (scale j)) := measurableSet_closedBall
  have hBc : IsCompact (Metric.closedBall ζ (scale j)) := isCompact_closedBall ζ (scale j)
  have hvolB : volume.real (Metric.closedBall ζ (scale j)) =
      (scale j ^ (k + 1)) ^ 2 * V₁ := by
    rw [measureReal_def, volume_closedBall_eq hs ζ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring]
    rfl
  obtain ⟨vB, hvBdef⟩ : ∃ v, v = volume.real (Metric.closedBall ζ (scale j)) := ⟨_, rfl⟩
  rw [← hvBdef] at hvolB
  have hvB : 0 < vB := by rw [hvolB]; positivity
  have hcontS : Continuous fun x => partialComponent a p j x :=
    continuous_finsetSum _ fun i _ => continuous_layerComponent hk i p (a i)
  have hcontF : ∀ i, Continuous fun x => |layerComponent i p (a i) x| := fun i =>
    (continuous_layerComponent hk i p (a i)).abs
  have hmv : ∀ x ∈ Metric.closedBall ζ (scale j),
      |partialComponent a p j ζ| ≤ |partialComponent a p j x| + C₁ := by
    intro x hx
    have hg := contDiff_partialComponent hk a p j (scale j) ζ
    have hx' : heisDist ζ x ≤ scale j := by
      rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm] at hx
      exact hx
    have hw := norm_coordVector_chart_le hk hs hx'
    have hbound : ∀ w ∈ Metric.closedBall (0 : CoordinateSpace k) 1,
        ‖fderiv ℝ (fun w => partialComponent a p j (rescaledPoint (scale j) ζ w)) w‖ ≤ C₁ := by
      intro w hw'
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)
        (f := fderiv ℝ fun w => partialComponent a p j (rescaledPoint (scale j) ζ w)),
        norm_iteratedFDeriv_fderiv]
      exact hC₁ a hai j j ζ w le_rfl (mem_closedBall_zero_iff.1 hw')
    have h := (convex_closedBall (0 : CoordinateSpace k) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (contDiff_infty_iff_fderiv.1 hg).1 w) hbound
      (Metric.mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 hw)
    simp only [sub_zero, rescaledPoint_zero, rescaledPoint_chart hs] at h
    rw [Real.norm_eq_abs] at h
    have h' := h.trans (mul_le_of_le_one_right hC₁0 hw)
    have h'' := abs_sub_abs_le_abs_sub (partialComponent a p j ζ) (partialComponent a p j x)
    rw [abs_sub_comm] at h''
    linarith
  have hint1 : IntegrableOn (fun x => |partialComponent a p j x| + C₁)
      (Metric.closedBall ζ (scale j)) :=
    (hcontS.abs.add continuous_const).continuousOn.integrableOn_compact hBc
  have h1 : vB * |partialComponent a p j ζ| ≤
      (∫ x in Metric.closedBall ζ (scale j), |partialComponent a p j x|) + vB * C₁ := by
    have h := setIntegral_mono_on (integrableOn_const hBc.measure_lt_top.ne) hint1 hB hmv
    rw [setIntegral_const, smul_eq_mul, integral_add (hcontS.abs.continuousOn.integrableOn_compact
      hBc) (integrableOn_const hBc.measure_lt_top.ne), setIntegral_const, smul_eq_mul,
      ← hvBdef] at h
    exact h
  have hfi : ∀ i, IntegrableOn (fun x => |layerComponent i p (a i) x|)
      (Metric.closedBall ζ (scale j)) := fun i => (hcontF i).continuousOn.integrableOn_compact hBc
  have h2 : ∫ x in Metric.closedBall ζ (scale j), |partialComponent a p j x| ≤
      vB * ‖horizontalEquiv k p‖ + ∑ i ∈ a.support with ¬ i ≤ j,
        ∫ x in Metric.closedBall ζ (scale j), |layerComponent i p (a i) x| := by
    have hc : IntegrableOn (fun _ => ‖horizontalEquiv k p‖) (Metric.closedBall ζ (scale j)) :=
      integrableOn_const hBc.measure_lt_top.ne
    have hsum : IntegrableOn (fun x => ∑ i ∈ a.support with ¬ i ≤ j, |layerComponent i p (a i) x|)
        (Metric.closedBall ζ (scale j)) := integrable_finsetSum _ fun i _ => hfi i
    calc ∫ x in Metric.closedBall ζ (scale j), |partialComponent a p j x| ≤
          ∫ x in Metric.closedBall ζ (scale j), (‖horizontalEquiv k p‖ +
            ∑ i ∈ a.support with ¬ i ≤ j, |layerComponent i p (a i) x|) :=
          setIntegral_mono_on (hcontS.abs.continuousOn.integrableOn_compact hBc) (hc.add hsum)
            hB fun x _ => (abs_upper_le hk a p j x).trans
              (add_le_add (abs_inner_gradientField_le hk ha p x) le_rfl)
      _ = _ := by
          rw [integral_add hc hsum, setIntegral_const, smul_eq_mul,
            integral_finsetSum _ fun i _ => hfi i, ← hvBdef]
  have h3 : ∀ i ∈ a.support.filter fun i => ¬ i ≤ j,
      ∫ x in Metric.closedBall ζ (scale j), |layerComponent i p (a i) x| ≤
        √vB * (√C₂ * scale i ^ (k + 1)) := by
    intro i _
    obtain ⟨hint, hle⟩ := hC₂ i (a i)
    have hsq := sq_setIntegral_abs_le hBc.measure_lt_top.ne
      (continuous_layerComponent hk i p (a i)).aestronglyMeasurable hint.integrableOn
    rw [← hvBdef] at hsq
    have h4 : ∫ x in Metric.closedBall ζ (scale j), layerComponent i p (a i) x ^ 2 ≤
        C₂ * scale i ^ (2 * k + 2) := by
      refine (setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)).trans
        (hle.trans ?_)
      have := hai i
      have h5 : ‖a i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a i)]
      have := scale_pos i
      calc C₂ * scale i ^ (2 * k + 2) * ‖a i‖ ^ 2 ≤ C₂ * scale i ^ (2 * k + 2) * 1 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = C₂ * scale i ^ (2 * k + 2) := mul_one _
    have h6 : (∫ x in Metric.closedBall ζ (scale j), |layerComponent i p (a i) x|) ^ 2 ≤
        (√vB * (√C₂ * scale i ^ (k + 1))) ^ 2 := by
      have := scale_pos i
      rw [mul_pow, mul_pow, Real.sq_sqrt hvB.le, Real.sq_sqrt hC₂0, ← pow_mul,
        show (k + 1) * 2 = 2 * k + 2 by ring]
      exact hsq.trans (mul_le_mul_of_nonneg_left h4 hvB.le)
    have := scale_pos i
    exact (abs_le_of_sq_le_sq' h6 (by positivity)).2
  have h7 : ∑ i ∈ a.support with ¬ i ≤ j, scale i ^ (k + 1) ≤ scale j ^ (k + 1) := by
    calc ∑ i ∈ a.support with ¬ i ≤ j, scale i ^ (k + 1) ≤
          ∑ i ∈ a.support with ¬ i ≤ j, scale j ^ k * scale i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : j < i := not_le.1 (Finset.mem_filter.1 hi).2
          have hle : scale i ≤ scale j := by
            rw [scale, scale]
            exact zpow_le_zpow_right₀ one_le_two (by linarith)
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (scale_pos i).le hle k)
            (scale_pos i).le
      _ = scale j ^ k * ∑ i ∈ a.support with ¬ i ≤ j, scale i := by rw [Finset.mul_sum]
      _ ≤ scale j ^ k * scale j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := sum_scale_gt_le a.support j
          rw [show (a.support.filter fun i => ¬ i ≤ j) = a.support.filter fun i => j < i from
            Finset.filter_congr fun i _ => not_le]
          exact h
      _ = scale j ^ (k + 1) := (pow_succ _ _).symm
  have h8 : vB * |partialComponent a p j ζ| ≤
      vB * (‖horizontalEquiv k p‖ + C₁) + √vB * (√C₂ * scale j ^ (k + 1)) := by
    have h9 := Finset.sum_le_sum h3
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h9
    have h10 : √vB * (√C₂ * ∑ i ∈ a.support with ¬ i ≤ j, scale i ^ (k + 1)) ≤
        √vB * (√C₂ * scale j ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    linarith
  have hsqrt : √vB = scale j ^ (k + 1) * √V₁ := by
    rw [hvolB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h11 : √vB * (√C₂ * scale j ^ (k + 1)) = vB * (√C₂ / √V₁) := by
    calc √vB * (√C₂ * scale j ^ (k + 1)) =
          scale j ^ (k + 1) * √V₁ * (√C₂ * scale j ^ (k + 1)) := by
          rw [hsqrt]
      _ = (scale j ^ (k + 1)) ^ 2 * √C₂ * (V₁ / √V₁) := by rw [Real.div_sqrt]; ring
      _ = vB * (√C₂ / √V₁) := by rw [hvolB]; ring
  rw [h11, ← mul_add] at h8
  have := le_of_mul_le_mul_left h8 hvB
  linarith

end

end B0197
