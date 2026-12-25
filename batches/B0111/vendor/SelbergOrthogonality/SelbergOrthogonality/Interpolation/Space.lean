module

public import SelbergDefinitions.Interpolation.Space
public import SelbergOrthogonality.Recovery.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped NNReal ENNReal

namespace Selberg.Interpolation

theorem wtN_measurable (a b : ℝ) : Measurable (wtN a b) :=
  continuous_real_toNNReal.measurable.comp
    ((measurable_id.pow_const _).add (measurable_id.pow_const _))

theorem wt_pos {a b x : ℝ} (hx : 0 < x) : 0 < wt a b x := by
  unfold wt; positivity

theorem wtN_coe {a b x : ℝ} (hx : 0 < x) : (wtN a b x : ℝ) = wt a b x :=
  Real.coe_toNNReal _ (wt_pos hx).le

theorem spM_ae (a b : ℝ) : ae (spM a b) = ae (volume.restrict (Ioi (0 : ℝ))) := by
  apply Filter.ext
  intro s
  change (∀ᵐ x ∂spM a b, x ∈ s) ↔ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ s
  rw [spM, ae_withDensity_iff (wtN_measurable a b).coe_nnreal_ennreal]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hy
    apply hx
    have hp : 0 < x := hy
    simp only [ne_eq, ENNReal.coe_eq_zero, wtN]
    exact ne_of_gt (Real.toNNReal_pos.mpr (wt_pos hp))
  · intro h
    exact h.mono (fun _ hx _ => hx)

theorem sp_aesm {a b : ℝ} (f : Sp a b) :
    AEStronglyMeasurable (f : ℝ → ℂ) (volume.restrict (Ioi 0)) :=
  (Lp.stronglyMeasurable f).aestronglyMeasurable

theorem sp_integrable_wt {a b : ℝ} (f : Sp a b) :
    IntegrableOn (fun x => ‖f x‖ * wt a b x) (Ioi 0) := by
  have h0 : Integrable (fun x => ‖f x‖) (spM a b) := (L1.integrable_coeFn f).norm
  have h := (integrable_withDensity_iff_integrable_coe_smul (wtN_measurable a b)).mp h0
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul, wtN_coe hx, mul_comm]

theorem integrable_left {a b : ℝ} {f : ℝ → ℂ} (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun x => ‖f x‖ * wt a b x) (Ioi 0)) :
    IntegrableOn (fun x => ‖f x‖ * x ^ (-a)) (Ioi 0) := by
  refine h.mono' (hfm.norm.mul ?_) ?_
  · exact (measurable_id.pow_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold wt
    have : 0 ≤ x ^ (-b) := by positivity
    have : 0 ≤ ‖f x‖ := norm_nonneg _
    nlinarith

theorem integrable_right {a b : ℝ} {f : ℝ → ℂ} (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun x => ‖f x‖ * wt a b x) (Ioi 0)) :
    IntegrableOn (fun x => ‖f x‖ * x ^ (-b)) (Ioi 0) := by
  have h' : IntegrableOn (fun x => ‖f x‖ * wt b a x) (Ioi 0) := by
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    unfold wt; ring
  exact integrable_left hfm h'

theorem sp_int_a {a b : ℝ} (f : Sp a b) : IntegrableOn (fun x => ‖f x‖ * x ^ (-a)) (Ioi 0) :=
  integrable_left (sp_aesm f) (sp_integrable_wt f)

theorem sp_int_b {a b : ℝ} (f : Sp a b) : IntegrableOn (fun x => ‖f x‖ * x ^ (-b)) (Ioi 0) :=
  integrable_right (sp_aesm f) (sp_integrable_wt f)

theorem sp_norm {a b : ℝ} (f : Sp a b) : ‖f‖ = testNorm a f + testNorm b f := by
  rw [L1.norm_eq_integral_norm]
  change (∫ x, ‖f x‖ ∂(volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => (wtN a b x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (wtN_measurable a b)]
  unfold testNorm
  rw [← integral_add (sp_int_a f) (sp_int_b f)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change (wtN a b x : ℝ) * ‖f x‖ = _
  rw [wtN_coe hx]
  unfold wt; ring

theorem testNorm_le_sp_a {a b : ℝ} (f : Sp a b) : testNorm a f ≤ ‖f‖ := by
  rw [sp_norm]
  have : 0 ≤ testNorm b f := setIntegral_nonneg measurableSet_Ioi
    (fun x hx => mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt hx) _))
  linarith

theorem testNorm_le_sp_b {a b : ℝ} (f : Sp a b) : testNorm b f ≤ ‖f‖ := by
  rw [sp_norm]
  have : 0 ≤ testNorm a f := setIntegral_nonneg measurableSet_Ioi
    (fun x hx => mul_nonneg (norm_nonneg _) (rpow_nonneg (le_of_lt hx) _))
  linarith

theorem lintegral_spM {a b : ℝ} {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x, ‖g x‖ₑ ∂spM a b = ∫⁻ x in Ioi 0, ENNReal.ofReal (‖g x‖ * wt a b x) := by
  rw [spM, lintegral_withDensity_eq_lintegral_mul₀ (wtN_measurable a b).coe_nnreal_ennreal.aemeasurable
    hg.enorm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
  rfl

theorem memLp_of_bound {a b B : ℝ} {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hB : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖g x‖ * wt a b x) ≤ ENNReal.ofReal B) :
    MemLp g 1 (spM a b) := by
  have hg' : AEStronglyMeasurable g (spM a b) := hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm hg', lintegral_spM hg]
  exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top

theorem norm_toLp_le {a b B : ℝ} {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hB : ∫⁻ x in Ioi 0, ENNReal.ofReal (‖g x‖ * wt a b x) ≤ ENNReal.ofReal B) (hB0 : 0 ≤ B) :
    ‖(memLp_of_bound hg hB).toLp g‖ ≤ B := by
  have hg' : AEStronglyMeasurable g (spM a b) := hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm hg', lintegral_spM hg]
  exact ENNReal.toReal_le_of_le_ofReal hB0 hB

end Selberg.Interpolation
