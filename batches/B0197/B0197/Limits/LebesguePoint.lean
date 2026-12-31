module

public import B0197.Limits.HilbertVanishing

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric

noncomputable section

variable {l : ℕ} [Fact (0 < l)]

theorem abs_integral_mul_sub_le {N : Heis l → ℝ} (hN : Integrable N) {g₀ : Heis l} {r K : ℝ}
    (hr : 0 < r) {s : Heis l → ℝ} (hs : Continuous s)
    (hsb : ∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) :
    |(∫ g, s g * N g) - N g₀ * ∫ g, s g| ≤
      max K 0 * volume.real (closedBall (1 : Heis l) 1) *
        ⨍ g in closedBall g₀ r, |N g - N g₀| := by
  set B := closedBall g₀ r
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hB := volume_closedBall_ne_top g₀ r
  have hsB : ∀ g ∉ B, s g = 0 := fun g hg => by
    have h := hsb g
    rw [indicator_of_notMem hg, mul_zero] at h
    exact abs_nonpos_iff.1 h
  have hsK : ∀ g, |s g| ≤ K' / r ^ (2 * l + 2) * B.indicator 1 g := fun g =>
    (hsb g).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      (indicator_nonneg (fun _ _ => zero_le_one) g))
  have hone : Integrable (B.indicator (1 : Heis l → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (IntegrableOn.of_bound hB.lt_top aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ => by simp))
  have hind : Integrable (fun g => K' / r ^ (2 * l + 2) * B.indicator (1 : Heis l → ℝ) g) :=
    hone.const_mul _
  have hsi : Integrable s := hind.mono' hs.aestronglyMeasurable
    (Eventually.of_forall fun g => (Real.norm_eq_abs _).trans_le (hsK g))
  have hsN : Integrable fun g => s g * N g := (hN.norm.const_mul (K' / r ^ (2 * l + 2))).mono'
    (hs.aestronglyMeasurable.mul hN.aestronglyMeasurable) (Eventually.of_forall fun g => by
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((hsK g).trans ?_) (norm_nonneg _)
      refine mul_le_of_le_one_right (by positivity) ?_
      by_cases hg : g ∈ B
      · simp [indicator_of_mem hg]
      · simp [indicator_of_notMem hg])
  have hdiff : IntegrableOn (fun g => |N g - N g₀|) B :=
    (hN.integrableOn.sub (IntegrableOn.of_bound hB.lt_top aestronglyMeasurable_const |N g₀|
      (Eventually.of_forall fun _ => le_of_eq (Real.norm_eq_abs _)))).abs
  have e1 : (∫ g, s g * N g) - N g₀ * ∫ g, s g = ∫ g, s g * (N g - N g₀) := by
    rw [← integral_const_mul, ← integral_sub hsN (hsi.const_mul (N g₀))]
    exact integral_congr_ae (Eventually.of_forall fun g => by ring)
  have hbd : ∀ g, ‖s g * (N g - N g₀)‖ ≤
      K' / r ^ (2 * l + 2) * B.indicator (fun g => |N g - N g₀|) g := fun g => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hg : g ∈ B
    · have h := hsK g
      rw [indicator_of_mem hg, Pi.one_apply, mul_one] at h
      rw [indicator_of_mem hg]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · rw [hsB g hg, abs_zero, zero_mul, indicator_of_notMem hg, mul_zero]
  have hint3 : Integrable fun g => K' / r ^ (2 * l + 2) * B.indicator (fun g => |N g - N g₀|) g :=
    (hdiff.integrable_indicator measurableSet_closedBall).const_mul _
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint3 (Eventually.of_forall hbd)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_indicator measurableSet_closedBall, setAverage_eq, smul_eq_mul]
  have hvol : volume.real B = r ^ (2 * l + 2) * volume.real (closedBall (1 : Heis l) 1) := by
    simp only [measureReal_def, B]
    rw [volume_closedBall_eq hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hV : 0 < volume.real (closedBall (1 : Heis l) 1) := volume_closedBall_one_pos
  rw [hvol]
  field_simp
  rfl

theorem eventually_abs_integral_mul_sub_le {N : Heis l → ℝ} (hN : Integrable N) :
    ∀ᵐ g₀ ∂volume, ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      ∀ s : Heis l → ℝ, Continuous s →
        (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
          |(∫ g, s g * N g) - N g₀ * ∫ g, s g| ≤ ε := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
    hN.locallyIntegrable 1] with g₀ hg₀
  intro K ε hε
  have h := hg₀ (fun _ => g₀) id tendsto_id (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
    rw [one_mul]
    exact mem_closedBall_self hr.le)
  set V := volume.real (closedBall (1 : Heis l) 1)
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hV : 0 ≤ V := measureReal_nonneg
  set η := ε / (K' * V + 1)
  have hη : 0 < η := by positivity
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h (Iio_mem_nhds hη))
  refine ⟨u, hu, fun r hr hru s hs hsb => ?_⟩
  have havg : ⨍ g in closedBall g₀ r, ‖N g - N g₀‖ < η := hus ⟨hr, hru⟩
  simp only [Real.norm_eq_abs] at havg
  have havg0 : 0 ≤ ⨍ g in closedBall g₀ r, |N g - N g₀| := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => abs_nonneg _)
  refine (abs_integral_mul_sub_le hN hr hs hsb).trans ?_
  calc K' * V * ⨍ g in closedBall g₀ r, |N g - N g₀| ≤ K' * V * η :=
        mul_le_mul_of_nonneg_left havg.le (mul_nonneg hK' hV)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hK' hV]

end

end B0197
