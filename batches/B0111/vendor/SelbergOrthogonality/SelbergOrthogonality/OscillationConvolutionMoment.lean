module

public import SelbergOrthogonality.OscillationMeanSquare
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Selberg

private theorem compact_interval_memLp {g : ℝ → ℂ} (hg : Continuous g) (T : ℝ) :
    MemLp g (ENNReal.ofReal 2) ((volume : Measure ℝ).restrict (Ioc (-T) T)) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hg.continuousOn
  have hμ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-T) T)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hg.aestronglyMeasurable D
    ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => hD v (Ioc_subset_Icc_self hv))

private theorem weighted_vertical_integral_sq {T : ℝ} {k f : ℝ → ℂ}
    (hk : Continuous k) (hf : Continuous f) :
    ‖∫ v in Ioc (-T) T, k v*f v‖^2 ≤
      (∫ v in Ioc (-T) T, ‖k v‖) * (∫ v in Ioc (-T) T, ‖k v‖ * ‖f v‖^2) := by
  let u (v : ℝ) := (√‖k v‖ : ℂ)
  let w (v : ℝ) := u v*f v
  have hu : Continuous u := Complex.continuous_ofReal.comp (continuous_sqrt.comp hk.norm)
  have hw : Continuous w := hu.mul hf
  have hu' (v : ℝ) : ‖u v‖ = √‖k v‖ := by
    unfold u
    rw [Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  have hprod (v : ℝ) : ‖u v‖ * ‖w v‖ = ‖k v*f v‖ := by
    unfold w
    rw [norm_mul, norm_mul, hu', ← mul_assoc, ← pow_two, sq_sqrt (norm_nonneg _)]
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (compact_interval_memLp hu T) (compact_interval_memLp hw T)
  have hu₂ (v : ℝ) : ‖u v‖^2 = ‖k v‖ := by rw [hu', sq_sqrt (norm_nonneg _)]
  have hw₂ (v : ℝ) : ‖w v‖^2 = ‖k v‖ * ‖f v‖^2 := by
    unfold w
    rw [norm_mul, mul_pow, hu₂]
  simp_rw [hprod, rpow_two, hu₂, hw₂, ← sqrt_eq_rpow] at hc
  have hcs := (norm_integral_le_integral_norm (fun v => k v*f v)).trans hc
  have h := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow, sq_sqrt (integral_nonneg (fun _ => norm_nonneg _)),
    sq_sqrt (integral_nonneg (fun _ => by positivity))] at h
  exact h

theorem convolution_normalizedSecondMoment {T : ℝ} (hT : 0 < T)
    {k f : ℝ → ℂ} (hk : Continuous k) (hf : Continuous f) :
    normalizedSecondMoment (fun t => ∫ v in -T..T, k v * f (t+v)) T ≤
      √2 * (∫ v in -T..T, ‖k v‖) * normalizedSecondMoment f (2*T) := by
  let J := Ioc (-T) T
  let μ := (volume : Measure ℝ).restrict J
  let Q (v t : ℝ) := ‖k v‖ * ‖f (t+v)‖^2
  let C := ∫ v, ‖k v‖ ∂μ
  let F := ∫ t in -(2*T)..2*T, ‖f t‖^2
  have hT' : -T ≤ T := by linarith
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => sq_nonneg _)
  have hpt (t : ℝ) : ‖∫ v, k v*f (t+v) ∂μ‖^2 ≤ C * ∫ v, Q v t ∂μ :=
    weighted_vertical_integral_sq hk (hf.comp (continuous_const.add continuous_id))
  have hQ : Integrable (Function.uncurry Q) (μ.prod μ) := by
    have hh : Continuous (Function.uncurry Q) := by unfold Function.uncurry Q; fun_prop
    have hI := hh.continuousOn.integrableOn_compact (μ := volume.prod volume)
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -T) (b := T)))
    unfold μ
    rw [Measure.prod_restrict]
    exact hI.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hqt : Integrable (fun t => ∫ v, Q v t ∂μ) μ := hQ.integral_prod_right
  have hconv : AEStronglyMeasurable (fun t => ∫ v, k v*f (t+v) ∂μ) μ := by
    have hc : Continuous (fun p : ℝ × ℝ => k p.2 * f (p.1+p.2)) := by fun_prop
    exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hI : Integrable (fun t => ‖∫ v, k v * f (t+v) ∂μ‖^2) μ := by
    refine (hqt.const_mul C).mono' (hconv.norm.pow _) ?_
    exact ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
  have ht (v : ℝ) (hv : v ∈ J) : (∫ t, Q v t ∂μ) ≤ ‖k v‖*F := by
    unfold Q
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change (∫ t in Ioc (-T) T, ‖f (t+v)‖^2) ≤ F
    rw [← intervalIntegral.integral_of_le hT',
      intervalIntegral.integral_comp_add_right (f := fun t => ‖f t‖^2)]
    exact intervalIntegral.integral_mono_interval
      (by dsimp [J] at hv; linarith [hv.1]) (by linarith)
      (by dsimp [J] at hv; linarith [hv.2])
      (ae_of_all _ (fun _ => sq_nonneg _)) ((hf.norm.pow _).intervalIntegrable _ _)
  have hmain : (∫ t, ‖∫ v, k v * f (t+v) ∂μ‖^2 ∂μ) ≤ C^2*F := by
    refine (integral_mono hI (hqt.const_mul C) hpt).trans ?_
    rw [integral_const_mul, ← integral_integral_swap hQ]
    refine (mul_le_mul_of_nonneg_left ?_ hC).trans_eq (show C*(C*F) = C^2*F by ring)
    have hh := integral_mono_ae hQ.integral_prod_left
      (hk.norm.integrableOn_Ioc.mul_const F)
      ((ae_restrict_mem measurableSet_Ioc).mono ht)
    rw [integral_mul_const] at hh
    exact hh
  unfold normalizedSecondMoment
  simp only [intervalIntegral.integral_of_le hT']
  change √(T⁻¹ * ∫ t, ‖∫ v, k v * f (t+v) ∂μ‖^2 ∂μ) ≤ √2*C*√((2*T)⁻¹*F)
  refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hT.le))).trans_eq ?_
  rw [show T⁻¹*(C^2*F) = (2*C^2)*((2*T)⁻¹*F) by field_simp,
    sqrt_mul (by positivity : 0 ≤ 2*C^2), sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_sq hC]

end Selberg
