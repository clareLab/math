module

public import B0197.Profile.Mollifier

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ} [Fact (0 < k)]

theorem integrableOn_norm_closedBall (Y : HorizontalFields k) (R : ℝ) :
    IntegrableOn (fun y => ‖Y y‖) (closedBall (1 : Heis k) R) :=
  Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
    (map_continuous Y).norm.aestronglyMeasurable (M := ‖Y‖) (ae_of_all _ fun y => by
      rw [norm_norm]
      exact norm_zeroAtInfty_apply_le Y y)

theorem integral_translate_le (hk : 0 < k) {ε R : ℝ} (Y : HorizontalFields k) {x : Heis k}
    (hx : heisDist 1 x ≤ R) :
    ∫ g in closedBall (1 : Heis k) ε, ‖Y (g * x)‖ ≤
      ∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖ := by
  set B := closedBall (1 : Heis k) ε
  set F : Heis k → ℝ := fun y => B.indicator (fun g => ‖Y (g * x)‖) (y * x⁻¹) with hF
  have hint := (integrableOn_norm_closedBall Y (ε + R)).integrable_indicator
    (measurableSet_closedBall (x := (1 : Heis k)) (ε := ε + R))
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have e : ∫ g, B.indicator (fun g => ‖Y (g * x)‖) g = ∫ y, F y := by
    rw [← integral_mul_right_eq_self F x]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [hF, mul_inv_cancel_right]
  rw [e]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint (ae_of_all _ fun y => ?_)
  · exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · by_cases hy : y * x⁻¹ ∈ B
    · have hyR : y ∈ closedBall (1 : Heis k) (ε + R) := by
        rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
        rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at hy
        have h1 := heisDist_triangle hk 1 (y * x⁻¹) y
        have h2 : heisDist (y * x⁻¹) y = heisDist 1 x := by
          rw [heisDist_eq_one_left, mul_inv_rev, inv_inv, inv_mul_cancel_right]
        linarith
      simp only [hF, Set.indicator_of_mem hy, Set.indicator_of_mem hyR, inv_mul_cancel_right,
        le_refl]
    · simp only [hF, Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem abs_mollify_apply_le (hk : 0 < k) (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ)
    {σ : Heis k → HorizontalSpace k} (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (hrep : ∀ G : HorizontalFields k, L G = ∫ x, inner ℝ (σ x) (G x) ∂(variationMeasure L))
    (Y : HorizontalFields k) {B : ℝ} (hB : ∀ y, ‖Y y‖ ≤ B) (R : ℝ) :
    |mollify L ε Y| ≤ (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
      ((variationMeasure L).real Set.univ * (∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖) +
        volume.real (closedBall (1 : Heis k) ε) * B *
          (variationMeasure L).real (closedBall (1 : Heis k) R)ᶜ) := by
  set ν : Measure (Heis k) := (volume : Measure (Heis k)).restrict (closedBall (1 : Heis k) ε)
    with hν
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have hI0 : 0 ≤ ∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖ :=
    setIntegral_nonneg measurableSet_closedBall fun y _ => norm_nonneg _
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hcont : Continuous fun p : Heis k × Heis k => ‖Y (p.2 * p.1)‖ :=
    ((map_continuous Y).comp (continuous_mul_heis.comp continuous_swap)).norm
  have hprod : Integrable (Function.uncurry fun (x g : Heis k) => ‖Y (g * x)‖)
      ((variationMeasure L).prod ν) :=
    Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun p => by
      rw [Function.uncurry_apply_pair, norm_norm]
      exact hB _)
  have hprod' : Integrable (Function.uncurry fun (x g : Heis k) => ‖Y (g * x)‖)
      ((variationMeasure L).prod ν) := hprod
  have e1 : mollify L ε Y = (volume.real (closedBall (1 : Heis k) ε))⁻¹ *
      ∫ g, ∫ x, inner ℝ (σ x) (Y (g * x)) ∂(variationMeasure L) ∂ν := by
    rw [mollify_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    show L (pullback (translate g) Y) = ∫ x, inner ℝ (σ x) (Y (g * x)) ∂(variationMeasure L)
    rw [hrep]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [pullback_apply, translate_apply]
  have h2 : |∫ g, ∫ x, inner ℝ (σ x) (Y (g * x)) ∂(variationMeasure L) ∂ν| ≤
      ∫ g, ∫ x, ‖Y (g * x)‖ ∂(variationMeasure L) ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hprod.integral_prod_right (ae_of_all _ fun g => ?_)
    refine norm_integral_le_of_norm_le (Integrable.of_bound
      ((map_continuous Y).comp (continuous_mul_left_heis g)).norm.aestronglyMeasurable B
        (ae_of_all _ fun x => by
          rw [norm_norm]
          exact hB _)) (ae_of_all _ fun x => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (hσ1 x)
  have h3 : ∫ g, ∫ x, ‖Y (g * x)‖ ∂(variationMeasure L) ∂ν =
      ∫ x, ∫ g, ‖Y (g * x)‖ ∂ν ∂(variationMeasure L) :=
    (integral_integral_swap hprod').symm
  have hind0 : ∀ x, 0 ≤ (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x :=
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have h4 : ∀ x, ∫ g, ‖Y (g * x)‖ ∂ν ≤ (∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖) +
      volume.real (closedBall (1 : Heis k) ε) * B *
        (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x := by
    intro x
    by_cases hx : x ∈ closedBall (1 : Heis k) R
    · have hx' := hx
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at hx'
      calc ∫ g, ‖Y (g * x)‖ ∂ν ≤ ∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖ :=
            integral_translate_le hk Y hx'
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (mul_nonneg
            (measureReal_nonneg (μ := volume) (s := closedBall (1 : Heis k) ε)) hB0)
            (hind0 x))
    · have h5 : ‖∫ g, ‖Y (g * x)‖ ∂ν‖ ≤ B * volume.real (closedBall (1 : Heis k) ε) :=
        norm_setIntegral_le_of_norm_le_const (μ := volume)
          (f := fun g => ‖Y (g * x)‖) (s := closedBall (1 : Heis k) ε)
          measure_closedBall_lt_top (C := B) fun g _ => by
            rw [norm_norm]
            exact hB _
      have h1 : (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x = 1 :=
        Set.indicator_of_mem (Set.mem_compl hx) _
      calc ∫ g, ‖Y (g * x)‖ ∂ν ≤ B * volume.real (closedBall (1 : Heis k) ε) :=
            (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h5)
        _ = volume.real (closedBall (1 : Heis k) ε) * B *
            (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x := by
            rw [h1]
            ring
        _ ≤ _ := le_add_of_nonneg_left hI0
  have hF : Integrable (fun x => ∫ g, ‖Y (g * x)‖ ∂ν) (variationMeasure L) :=
    hprod.integral_prod_left
  have hi : Integrable (fun x => (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x)
      (variationMeasure L) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_closedBall.compl
  have hi' : Integrable (fun x => volume.real (closedBall (1 : Heis k) ε) * B *
      (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x) (variationMeasure L) :=
    hi.const_mul _
  have hq : Integrable (fun x => (∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖) +
      volume.real (closedBall (1 : Heis k) ε) * B *
        (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x) (variationMeasure L) :=
    (integrable_const _).add hi'
  have hqi : ∫ x, ((∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖) +
      volume.real (closedBall (1 : Heis k) ε) * B *
        (closedBall (1 : Heis k) R)ᶜ.indicator (1 : Heis k → ℝ) x) ∂(variationMeasure L) =
      (variationMeasure L).real Set.univ * (∫ y in closedBall (1 : Heis k) (ε + R), ‖Y y‖) +
        volume.real (closedBall (1 : Heis k) ε) * B *
          (variationMeasure L).real (closedBall (1 : Heis k) R)ᶜ := by
    rw [integral_add (integrable_const _) hi', integral_const, integral_const_mul,
      integral_indicator_one measurableSet_closedBall.compl, smul_eq_mul]
  have h5 := (integral_mono hF hq h4).trans hqi.le
  rw [e1, abs_mul, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (h2.trans (h3.le.trans h5)) (inv_nonneg.2 measureReal_nonneg)

theorem tendsto_mollify_apply (hk : 0 < k) (L : StrongDual ℝ (HorizontalFields k)) (ε : ℝ)
    {Y : ℕ → HorizontalFields k} {B : ℝ} (hB : ∀ n y, ‖Y n y‖ ≤ B)
    (hY : ∀ R, Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R, ‖Y n y‖) atTop (𝓝 0)) :
    Tendsto (fun n => mollify L ε (Y n)) atTop (𝓝 0) := by
  obtain ⟨σ, -, hσ1, hrep⟩ := exists_representation L
  have hc0 : 0 ≤ (volume.real (closedBall (1 : Heis k) ε))⁻¹ := inv_nonneg.2 measureReal_nonneg
  have hv0 : 0 ≤ volume.real (closedBall (1 : Heis k) ε) := measureReal_nonneg
  have hm0 : 0 ≤ (variationMeasure L).real Set.univ := measureReal_nonneg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 1)
  rw [Metric.tendsto_atTop]
  intro η hη
  have htail := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_compl_closedBall (variationMeasure L) (1 : Heis k))
  rw [ENNReal.toReal_zero] at htail
  obtain ⟨R₀, hR₀⟩ := (htail.eventually (gt_mem_nhds (show (0 : ℝ) < η /
    (2 * ((volume.real (closedBall (1 : Heis k) ε))⁻¹ * volume.real (closedBall (1 : Heis k) ε) *
      B + 1)) by positivity))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hY (ε + R₀))
    (η / (2 * ((volume.real (closedBall (1 : Heis k) ε))⁻¹ * (variationMeasure L).real Set.univ +
      1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := abs_mollify_apply_le hk L ε hσ1 hrep (Y n) (hB n) R₀
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall
    fun y _ => norm_nonneg _)] at h2
  have hT : (variationMeasure L).real (closedBall (1 : Heis k) R₀)ᶜ < η /
      (2 * ((volume.real (closedBall (1 : Heis k) ε))⁻¹ * volume.real (closedBall (1 : Heis k) ε) *
        B + 1)) := by
    rw [measureReal_def]
    exact hR₀
  generalize (volume.real (closedBall (1 : Heis k) ε))⁻¹ = c at hc0 h1 h2 hT
  generalize volume.real (closedBall (1 : Heis k) ε) = v at hv0 h1 hT
  generalize (variationMeasure L).real Set.univ = M at hm0 h1 h2
  generalize (variationMeasure L).real (closedBall (1 : Heis k) R₀)ᶜ = T at h1 hT
  generalize ∫ y in closedBall (1 : Heis k) (ε + R₀), ‖Y n y‖ = I at h1 h2
  have e1 : c * M * I ≤ η / 2 := by
    calc c * M * I ≤ c * M * (η / (2 * (c * M + 1))) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  have e2 : c * v * B * T < η / 2 := by
    rcases (mul_nonneg (mul_nonneg hc0 hv0) hB0).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      linarith
    calc c * v * B * T < c * v * B * (η / (2 * (c * v * B + 1))) :=
          mul_lt_mul_of_pos_left hT h0
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  have e3 : c * (M * I + v * B * T) = c * M * I + c * v * B * T := by ring
  linarith

end

end B0197
