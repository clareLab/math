-- Changed for B0111: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

noncomputable section
open Real Filter Set Metric MeasureTheory
namespace Selberg

theorem log_norm_le_circleAverage {h : ℂ → ℂ} {ρ : ℂ} {s : ℝ} (hs : 0 < s)
    (han : AnalyticOnNhd ℂ h (closedBall ρ s)) (h0 : h ρ ≠ 0) :
    Real.log ‖h ρ‖ ≤ circleAverage (fun z => Real.log ‖h z‖) ρ s := by
  have han' : AnalyticOnNhd ℂ h (closedBall ρ |s|) := by rwa [abs_of_pos hs]
  rw [han'.circleAverage_log_norm h0]
  have : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor h (closedBall ρ |s|) u : ℝ) *
      Real.log (s * ‖ρ - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ closedBall ρ |s|
    · have hd := MeromorphicOn.AnalyticOnNhd.divisor_nonneg han' u
      apply mul_nonneg (by exact_mod_cast hd)
      by_cases hρ : u = ρ
      · subst hρ; simp
      · apply Real.log_nonneg
        rw [mem_closedBall, abs_of_pos hs, dist_eq_norm] at hu
        have hpos : 0 < ‖ρ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hρ))
        rw [norm_sub_rev] at hu
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hu
    · simp [hu]
  linarith

theorem circle_large_measure {h : ℂ → ℂ} {ρ : ℂ} {s L δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hL : 0 ≤ L) (han : AnalyticOnNhd ℂ h (closedBall ρ s)) (h1 : 1 ≤ ‖h ρ‖)
    (hb : ∀ z ∈ sphere ρ s, ‖h z‖ ≤ Real.exp L) :
    2 * π * δ ≤ (L + δ) *
      volume.real ({θ : ℝ | Real.exp (-δ) < ‖h (circleMap ρ s θ)‖} ∩ Ioo (-π) π) := by
  have hs' : |s| = s := abs_of_pos hs
  have hanA : AnalyticOnNhd ℂ h (closedBall ρ |s|) := by rwa [hs']
  have h0 : h ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcont : Continuous (fun θ => h (circleMap ρ s θ)) := by
    apply ContinuousOn.comp_continuous (s := closedBall ρ s)
      (fun z hz => (han z hz).continuousAt.continuousWithinAt) (continuous_circleMap ρ s)
    intro θ
    exact sphere_subset_closedBall (circleMap_mem_sphere ρ hs.le θ)
  set G := {θ : ℝ | Real.exp (-δ) < ‖h (circleMap ρ s θ)‖} with hGdef
  have hG : MeasurableSet G := (isOpen_lt continuous_const hcont.norm).measurableSet
  set φ : ℂ → ℝ := fun z => if Real.exp (-δ) < ‖h z‖ then L else -δ with hφ
  set φ₂ : ℂ → ℝ := fun z => if h z = 0 then 0 else φ z with hφ₂
  have hjensen := log_norm_le_circleAverage hs han h0
  have hlog0 : 0 ≤ Real.log ‖h ρ‖ := Real.log_nonneg h1
  have hle : ∀ z ∈ sphere ρ |s|, Real.log ‖h z‖ ≤ φ₂ z := by
    intro z hz
    rw [hs'] at hz
    by_cases hz0 : h z = 0
    · simp [φ₂, hz0]
    · have hpos : 0 < ‖h z‖ := norm_pos_iff.mpr hz0
      simp only [φ₂, φ, hz0, ite_false]
      split_ifs with hbig
      · calc Real.log ‖h z‖ ≤ Real.log (Real.exp L) := Real.log_le_log hpos (hb z hz)
          _ = L := Real.log_exp L
      · push Not at hbig
        calc Real.log ‖h z‖ ≤ Real.log (Real.exp (-δ)) := Real.log_le_log hpos hbig
          _ = -δ := Real.log_exp _
  have hint1 : CircleIntegrable (fun z => Real.log ‖h z‖) ρ s := by
    have := (hanA.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    exact this
  have hmeas₂ : Measurable (fun θ => φ₂ (circleMap ρ s θ)) := by
    have hZ : MeasurableSet {θ : ℝ | h (circleMap ρ s θ) = 0} :=
      (isClosed_eq hcont continuous_const).measurableSet
    exact Measurable.ite hZ measurable_const (Measurable.ite hG measurable_const measurable_const)
  have hint2 : CircleIntegrable φ₂ ρ s := by
    unfold CircleIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
    refine Measure.integrableOn_of_bounded (M := L + δ) measure_Ioc_lt_top.ne hmeas₂.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    simp only [φ₂, φ]
    split_ifs <;> simp [abs_of_nonneg hL, abs_of_pos hδ] <;> linarith
  have hcd := AnalyticOnNhd.preimage_zero_mem_codiscreteWithin hanA h0 (by simp)
    ((convex_closedBall ρ |s|).isConnected (nonempty_closedBall.mpr (abs_nonneg s)))
  have hφeq : circleAverage φ₂ ρ s = circleAverage φ ρ s := by
    apply circleAverage_congr_codiscreteWithin _ hs.ne'
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hcd] with z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp [φ₂, hz]
  have hind : (fun θ => φ (circleMap ρ s θ)) = fun θ => -δ + (L + δ) * G.indicator 1 θ := by
    funext θ
    simp only [φ, G, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> ring
  have hφval : circleAverage φ ρ s =
      (2 * π)⁻¹ * (-(2 * π * δ) + (L + δ) * volume.real (G ∩ Ioo (-π) π)) := by
    rw [circleAverage_eq_integral_add (-π), smul_eq_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right (fun θ => φ (circleMap ρ s θ)) (-π), hind]
    have hi1 : IntervalIntegrable (fun _ : ℝ => -δ) volume (0 + -π) (2 * π + -π) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun θ : ℝ => (L + δ) * G.indicator 1 θ) volume
        (0 + -π) (2 * π + -π) := by
      apply IntervalIntegrable.const_mul
      exact (intervalIntegrable_const (c := (1:ℝ))).mono_fun
        ((measurable_const.indicator hG).aestronglyMeasurable)
        (Eventually.of_forall fun θ => by
          simp only [Set.indicator, Pi.one_apply]; split_ifs <;> simp)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_indicator_one hG, smul_eq_mul]
    rw [show (0:ℝ) + -π = -π by ring, show 2 * π + -π = π by ring]
    rw [Measure.real_def, Measure.restrict_apply hG, ← Measure.real_def]
    ring
  have hmono := circleAverage_mono hint1 hint2 hle
  rw [hφeq, hφval] at hmono
  have h2pi : 0 < 2 * π := two_pi_pos
  have := le_trans hlog0 (le_trans hjensen hmono)
  rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr h2pi)] at this
  linarith

theorem polar_circleMap (ρ : ℂ) (p : ℝ × ℝ) :
    ρ + Complex.polarCoord.symm p = circleMap ρ p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

theorem disc_large_measure {h : ℂ → ℂ} {ρ : ℂ} {r L δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hL : 0 ≤ L) (han : AnalyticOnNhd ℂ h (closedBall ρ r)) (h1 : 1 ≤ ‖h ρ‖)
    (hb : ∀ z ∈ closedBall ρ r, ‖h z‖ ≤ Real.exp L) :
    ENNReal.ofReal (π * r ^ 2 * δ / (L + δ)) ≤
      volume (ball ρ r ∩ {z | Real.exp (-δ) < ‖h z‖}) := by
  set S := ball ρ r ∩ {z | Real.exp (-δ) < ‖h z‖} with hSdef
  have hSo : IsOpen S := by
    have hc : ContinuousOn h (ball ρ r) := fun z hz =>
      (han z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_const continuous_norm)
  have hS : MeasurableSet S := hSo.measurableSet
  have hLδ : 0 < L + δ := by linarith
  set c : ℝ := 2 * π * δ / (L + δ)
  have hc0 : 0 ≤ c := by positivity
  have hcirc : ∀ x ∈ Ioo 0 r, ENNReal.ofReal c ≤
      volume ({θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} ∩ Ioo (-π) π) := by
    intro x hx
    have hsub : closedBall ρ x ⊆ closedBall ρ r := closedBall_subset_closedBall hx.2.le
    have key := circle_large_measure hx.1 hδ hL (han.mono hsub) h1
      (fun z hz => hb z (hsub (sphere_subset_closedBall hz)))
    have hset : {θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} =
        {θ : ℝ | Real.exp (-δ) < ‖h (circleMap ρ x θ)‖} := by
      ext θ
      simp only [Set.mem_ofPred_eq, polar_circleMap, hSdef, Set.mem_inter_iff, mem_ball]
      constructor
      · exact fun h' => h'.2
      · intro h'
        refine ⟨?_, h'⟩
        rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hx.1]
        exact hx.2
    have hfin : volume ({θ : ℝ | Real.exp (-δ) < ‖h (circleMap ρ x θ)‖} ∩ Ioo (-π) π) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_Ioo_lt_top).ne
    rw [hset, ← ENNReal.ofReal_toReal hfin, ← Measure.real_def]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hLδ]
    linarith [key]
  have hpc : Continuous (fun p : ℝ × ℝ => ρ + Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * S.indicator 1 (ρ + Complex.polarCoord.symm p)) :=
    (measurable_fst.ennreal_ofReal).mul ((measurable_const.indicator hS).comp hpc.measurable)
  have hint : ∫⁻ x in Ioo 0 r, ENNReal.ofReal x = ENNReal.ofReal (r ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_id]
      ring_nf
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.1.le
  calc ENNReal.ofReal (π * r ^ 2 * δ / (L + δ))
      = ∫⁻ x in Ioo 0 r, ENNReal.ofReal x * ENNReal.ofReal c := by
        rw [lintegral_mul_const _ measurable_id'.ennreal_ofReal, hint,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c]
        field_simp
    _ ≤ ∫⁻ x in Ioo 0 r, ENNReal.ofReal x *
          volume ({θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} ∩ Ioo (-π) π) :=
        setLIntegral_mono' measurableSet_Ioo (fun x hx => by gcongr; exact hcirc x hx)
    _ = ∫⁻ x in Ioo 0 r, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal x * S.indicator 1 (ρ + Complex.polarCoord.symm (x, θ)) := by
        apply lintegral_congr
        intro x
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hA : MeasurableSet ({θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} ∩
            Ioo (-π) π) :=
          (show MeasurableSet {θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} from
            hS.preimage (hpc.comp (Continuous.prodMk_right x)).measurable).inter measurableSet_Ioo
        rw [← lintegral_indicator_one hA]
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro θ
        have e : (θ ∈ {θ : ℝ | ρ + Complex.polarCoord.symm (x, θ) ∈ S} ∩ Ioo (-π) π) ↔
            (ρ + Complex.polarCoord.symm (x, θ) ∈ S ∧ θ ∈ Ioo (-π) π) := Iff.rfl
        simp only [Set.indicator, e, Pi.one_apply]
        by_cases hA' : ρ + Complex.polarCoord.symm (x, θ) ∈ S
        · by_cases hB : θ ∈ Ioo (-π) π
          · rw [ite_eq_left ⟨hA', hB⟩, ite_eq_left hB, ite_eq_left hA']
          · rw [ite_eq_right (fun h => hB h.2), ite_eq_right hB]
        · by_cases hB : θ ∈ Ioo (-π) π
          · rw [ite_eq_right (fun h => hA' h.1), ite_eq_left hB, ite_eq_right hA']
          · rw [ite_eq_right (fun h => hB h.2), ite_eq_right hB]
    _ = ∫⁻ p in Ioo 0 r ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * S.indicator 1 (ρ + Complex.polarCoord.symm p) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hmeas.aemeasurable]
    _ ≤ ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 • S.indicator 1 (ρ + Complex.polarCoord.symm p) := by
        simp only [smul_eq_mul]
        apply lintegral_mono_set
        rw [Complex.polarCoord_target]
        exact Set.prod_mono Ioo_subset_Ioi_self subset_rfl
    _ = ∫⁻ w, S.indicator 1 (ρ + w) :=
        Complex.lintegral_comp_polarCoord_symm (fun w => S.indicator 1 (ρ + w))
    _ = ∫⁻ z, S.indicator 1 z := lintegral_add_left_eq_self (S.indicator 1) ρ
    _ = volume S := lintegral_indicator_one hS

end Selberg
