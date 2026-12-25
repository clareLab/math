module

public import SelbergOrthogonality.Recovery.MainTermGammaBounds
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg

theorem integrable_decay : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  simpa [Real.norm_eq_abs] using h

theorem exp_decay_le {a p : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, (1 + |t|) ^ p * Real.exp (-(a * |t|)) ≤ C * (1 + |t|) ^ (-2 : ℝ) := by
  set N := ⌈p + 2⌉₊ with hN
  refine ⟨Real.exp a * (N.factorial / a ^ N), by positivity, fun t => ?_⟩
  set u := 1 + |t| with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith [abs_nonneg t]
  have hu0 : 0 < u := by linarith
  have hpow : u ^ (p + 2) ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil _)
  have hfac : (a * u) ^ N / N.factorial ≤ Real.exp (a * u) := Real.pow_div_factorial_le_exp (a * u) (by positivity) N
  have hexp : Real.exp (-(a * |t|)) = Real.exp a * Real.exp (-(a * u)) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; ring
  have hu2 : u ^ (-2 : ℝ) * u ^ (p + 2) = u ^ p := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have key : u ^ (p + 2) * Real.exp (-(a * u)) ≤ N.factorial / a ^ N := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [Real.rpow_natCast] at hpow
    have h1 : (a * u) ^ N = a ^ N * u ^ N := mul_pow a u N
    rw [h1, div_le_iff₀ (by positivity)] at hfac
    calc u ^ (p + 2) * a ^ N ≤ u ^ N * a ^ N := by gcongr
      _ = a ^ N * u ^ N := by ring
      _ ≤ _ := by linarith
  calc u ^ p * Real.exp (-(a * |t|)) = Real.exp a * (u ^ (-2 : ℝ) * (u ^ (p + 2) * Real.exp (-(a * u)))) := by
        rw [hexp, ← hu2]; ring
    _ ≤ Real.exp a * (u ^ (-2 : ℝ) * (N.factorial / a ^ N)) := by gcongr
    _ = _ := by ring

theorem vertical_shift {F : ℂ → ℂ} {a b : ℝ}
    (hF : DifferentiableOn ℂ F {z | z.re ∈ uIcc a b})
    (ha : Integrable (fun t : ℝ => F (line a t))) (hb : Integrable (fun t : ℝ => F (line b t)))
    (hbottom : Tendsto (fun T : ℝ => ∫ u in a..b, F (line u (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ u in a..b, F (line u T)) atTop (𝓝 0)) :
    (∫ t : ℝ, F (line a t)) = ∫ t : ℝ, F (line b t) := by
  have h₁ := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hh := ((hbottom.sub htop).add (h₁.const_mul Complex.I)).sub (h₂.const_mul Complex.I)
  have h : 0 - 0 + Complex.I * (∫ t : ℝ, F (line b t)) - Complex.I * (∫ t : ℝ, F (line a t)) = 0 := by
    apply tendsto_nhds_unique hh
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun T => ?_
    have hd : DifferentiableOn ℂ F (Complex.re ⁻¹' uIcc (line a (-T)).re (line b T).re ∩
        Complex.im ⁻¹' uIcc (line a (-T)).im (line b T).im) :=
      hF.mono (fun z hx => by
        change z.re ∈ uIcc a b
        simpa only [mem_preimage, line_re] using hx.1)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (line a (-T)) (line b T) hd
    simp only [line_re, line_im, smul_eq_mul] at h
    simpa only [line, id_eq] using h.symm
  rw [sub_zero, zero_add, sub_eq_zero] at h
  exact (mul_left_cancel₀ Complex.I_ne_zero h).symm

theorem integrable_of_line_bound {F : ℂ → ℂ} {σ C : ℝ} (hF : Continuous fun t : ℝ => F (line σ t))
    (hb : ∀ t : ℝ, ‖F (line σ t)‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    Integrable (fun t : ℝ => F (line σ t)) :=
  (integrable_decay.const_mul C).mono' hF.aestronglyMeasurable (Eventually.of_forall hb)

theorem shift_of_bound {F : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hF : DifferentiableOn ℂ F {z | z.re ∈ Icc a b})
    (hb : ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖F (line σ t)‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, F (line a t)) = ∫ t : ℝ, F (line b t) := by
  have hF' : DifferentiableOn ℂ F {z | z.re ∈ uIcc a b} := by rwa [uIcc_of_le hab]
  have hcont (σ : ℝ) (hσ : σ ∈ Icc a b) : Continuous fun t : ℝ => F (line σ t) := by
    refine hF.continuousOn.comp_continuous (continuous_line σ) fun t => ?_
    simpa using hσ
  have hlim : Tendsto (fun T : ℝ => C * (1 + |T|) ^ (-2 : ℝ) * |b - a|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_abs_atTop_atTop)
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
    simpa using (h2.const_mul C).mul_const |b - a|
  have hside (g : ℝ → ℝ) (hg : ∀ T, |g T| = |T|) :
      Tendsto (fun T : ℝ => ∫ u in a..b, F (line u (g T))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hlim
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu' : u ∈ Icc a b := by
      rw [uIoc_of_le hab] at hu; exact ⟨hu.1.le, hu.2⟩
    rw [← hg T]
    exact hb u hu' (g T)
  exact vertical_shift hF' (integrable_of_line_bound (hcont a ⟨le_rfl, hab⟩) (hb a ⟨le_rfl, hab⟩))
    (integrable_of_line_bound (hcont b ⟨hab, le_rfl⟩) (hb b ⟨hab, le_rfl⟩))
    (hside (fun T => -T) (fun T => abs_neg T)) (hside id (fun T => rfl))

theorem vertical_norm_le' {e : ℝ → ℂ} {r x : ℝ} (he : ∀ t, (e t).re = r) (hx : 0 < x) (Φ : ℝ → ℂ) :
    ‖∫ t : ℝ, Φ t * (x : ℂ) ^ e t‖ ≤ x ^ r * ∫ t : ℝ, ‖Φ t‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_const_mul]
  congr 1
  ext t
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, he]
  ring

theorem vertical_norm_le {σ x : ℝ} (hx : 0 < x) (Φ : ℝ → ℂ) :
    ‖∫ t : ℝ, Φ t * (x : ℂ) ^ (line σ t - 1)‖ ≤ x ^ (σ - 1) * ∫ t : ℝ, ‖Φ t‖ :=
  vertical_norm_le' (fun t => by simp) hx Φ

theorem vertical_continuousOn' {e : ℝ → ℂ} {r : ℝ} (hec : Continuous e) (he : ∀ t, (e t).re = r)
    {Φ : ℝ → ℂ} (hΦ : Integrable Φ) :
    ContinuousOn (fun x : ℝ => ∫ t : ℝ, Φ t * (x : ℂ) ^ e t) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀ : 0 < x₀ := hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine continuousAt_of_dominated
    (bound := fun t => ‖Φ t‖ * ((x₀ / 2) ^ r + (2 * x₀) ^ r)) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
    exact hΦ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (hec.const_cpow (Or.inl hx0)))
  · filter_upwards [hnhds] with x hx
    refine Eventually.of_forall fun t => ?_
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, he]
    exact mul_le_mul_of_nonneg_left (rpow_le_add_of_mem (by linarith) hx.1.le hx.2.le) (norm_nonneg _)
  · exact hΦ.norm.mul_const _
  · refine Eventually.of_forall fun t => ?_
    refine continuousAt_const.mul ?_
    have h : ContinuousAt (fun z : ℂ => z ^ e t) (x₀ : ℂ) :=
      continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx₀)
    exact h.comp Complex.continuous_ofReal.continuousAt

theorem vertical_continuousOn {σ : ℝ} {Φ : ℝ → ℂ} (hΦ : Integrable Φ) :
    ContinuousOn (fun x : ℝ => ∫ t : ℝ, Φ t * (x : ℂ) ^ (line σ t - 1)) (Ioi 0) :=
  vertical_continuousOn' (r := σ - 1) (by unfold line; fun_prop) (fun t => by simp) hΦ

theorem vertical_pairing {σ : ℝ} {Φ : ℝ → ℂ} (hΦ : Integrable Φ) {f : ℝ → ℂ}
    (hf : MellinConvergent f σ) :
    ∫ x in Ioi (0 : ℝ), (∫ t : ℝ, Φ t * (x : ℂ) ^ (line σ t - 1)) * f x =
      ∫ t : ℝ, Φ t * mellin f (line σ t) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  let P : ℝ → ℝ → ℂ := fun x t => Φ t * (x : ℂ) ^ (line σ t - 1) * f x
  have hfi : Integrable (fun x : ℝ => x ^ (σ - 1) * ‖f x‖) μ := by
    have h := hf.norm
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have hPi : Integrable (Function.uncurry P) (μ.prod volume) := by
    refine (hfi.mul_prod hΦ.norm).mono' ?_ ?_
    · have hpow : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (line σ p.2 - 1)) (μ.prod volume) := by
        refine Measurable.aestronglyMeasurable ?_
        exact (Complex.measurable_ofReal.comp measurable_fst).pow (by unfold line; fun_prop)
      have hf' : AEStronglyMeasurable f μ := by
        have h := hf.aestronglyMeasurable
        have hc : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (1 - (σ : ℂ))) μ := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro x hx
          exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
            Complex.continuous_ofReal.continuousAt).continuousWithinAt
        refine (hc.smul h).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
        simp only [smul_eq_mul, Pi.mul_apply]
        rw [← mul_assoc, ← Complex.cpow_add _ _ hx0]
        simp
      exact (hΦ.aestronglyMeasurable.comp_snd.mul hpow).mul hf'.comp_fst
    · have hs : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      have ht := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := volume)
        (measurable_fst measurableSet_Ioi)).mpr (hs.mono (fun x hx =>
        Eventually.of_forall fun _ : ℝ => hx))
      filter_upwards [ht] with z hz
      simp only [Function.uncurry, P, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hz),
        Complex.sub_re, line_re, Complex.one_re]
      ring_nf
      exact le_rfl
  calc ∫ x in Ioi (0 : ℝ), (∫ t : ℝ, Φ t * (x : ℂ) ^ (line σ t - 1)) * f x
      = ∫ x, (∫ t : ℝ, P x t) ∂μ := by
        congr 1; ext x; rw [← integral_mul_const]
    _ = ∫ t : ℝ, ∫ x, P x t ∂μ := integral_integral_swap hPi
    _ = _ := by
        congr 1; ext t
        simp only [P, mul_assoc, integral_const_mul, mellin, smul_eq_mul]
        rfl

end Selberg
