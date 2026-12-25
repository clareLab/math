module

public import SelbergOrthogonality.Strip
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Selberg

private def smallDamping (ε : ℝ) (z : ℂ) : ℂ := Complex.exp (-(ε : ℂ) * Complex.cos z)

private theorem smallDamping_bound {ε x : ℝ} (hε : 0 ≤ ε) (hx : |x| ≤ 1) (t : ℝ) :
    ‖smallDamping ε (line x t)‖ ≤ exp (-(ε * cosh t/2)) := by
  have he : (Complex.cos (line x t)).re = cos x * cosh t := by
    rw [line, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hc : 1/2 ≤ cos x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs, one_pow] at h
    linarith [one_sub_sq_div_two_le_cos (x := x)]
  rw [smallDamping, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, he, exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hε (cosh_pos t).le)]

private theorem smallDamping_gaussian {f : ℂ → ℂ} (h : FiniteOrder f) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, |x| ≤ 1 → ∀ t : ℝ,
      ‖f (line x t) * smallDamping ε (line x t)‖ ≤ D * exp (-ε*t^2) := by
  obtain ⟨C, hC, d, hd⟩ := h
  obtain ⟨K, hK⟩ := exponent_bound (div_pos hC hε) d
  refine ⟨exp (ε*K), exp_pos _, fun x hx t => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hd _) (smallDamping_bound hε.le hx t) (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have he : C*(1 + ‖line x t‖)^d ≤ C*(2+|t|)^d := by
    gcongr C * ?_ ^ d
    linarith [line_norm_le hx t]
  have h := mul_le_mul_of_nonneg_left (hK t) hε.le
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hε.ne', mul_sub] at h
  linarith

private theorem smallDamping_integrable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : FiniteOrder f)
    {ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ 1) :
    Integrable (fun t => f (line x t) * smallDamping ε (line x t)) := by
  obtain ⟨D, _, hD⟩ := smallDamping_gaussian ho hε
  refine ((integrable_exp_neg_mul_sq hε).const_mul D).mono' ?_ (Eventually.of_forall (hD x hx))
  have hh : Continuous (fun t => f (line x t) * smallDamping ε (line x t)) := by
    unfold smallDamping
    have hl : Continuous (line x) := by unfold line; fun_prop
    exact (hf.continuous.comp hl).mul (by fun_prop)
  exact hh.aestronglyMeasurable

private theorem smallDamping_horizontal {f : ℂ → ℂ} (ho : FiniteOrder f)
    {ε x y : ℝ} (hε : 0 < ε) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    {r : ℝ → ℝ} (hr : Tendsto (fun T => r T ^ 2) atTop atTop) :
    Tendsto (fun T => ∫ u : ℝ in x..y, f (line u (r T)) * smallDamping ε (line u (r T)))
      atTop (𝓝 0) := by
  obtain ⟨D, _, hd⟩ := smallDamping_gaussian ho hε
  have ht := hr.const_mul_atTop hε
  have he := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul D).mul_const |y-x|
  simp only [mul_zero, zero_mul] at he
  apply squeeze_zero_norm (fun T => ?_) he
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have hu' := uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy) (uIoc_subset_uIcc hu)
  simpa only [neg_mul, Function.comp_apply, Pi.neg_apply, Pi.mul_apply] using hd u (abs_le.mpr hu') (r T)

private theorem smallDamping_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : FiniteOrder f)
    {ε x y : ℝ} (hε : 0 < ε) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (∫ t : ℝ, f (line x t) * smallDamping ε (line x t)) =
      ∫ t : ℝ, f (line y t) * smallDamping ε (line y t) := by
  have h₁ := smallDamping_horizontal ho hε hx hy (r := fun T => -T) (by
    simpa only [neg_sq] using (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) :
      Tendsto (fun T : ℝ => T^2) atTop atTop))
  have h₂ := smallDamping_horizontal ho hε hx hy (r := fun T => T) (tendsto_pow_atTop (by decide))
  have h₃ := intervalIntegral_tendsto_integral (smallDamping_integrable hf ho hε hy)
    tendsto_neg_atTop_atBot tendsto_id
  have h₄ := intervalIntegral_tendsto_integral (smallDamping_integrable hf ho hε hx)
    tendsto_neg_atTop_atBot tendsto_id
  have ht := ((h₁.sub h₂).add (h₃.const_mul Complex.I)).sub (h₄.const_mul Complex.I)
  have hz : (0:ℂ) - 0 + Complex.I * (∫ t, f (line y t) * smallDamping ε (line y t)) -
      Complex.I * (∫ t, f (line x t) * smallDamping ε (line x t)) = 0 := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun T => ?_
    have hdiff : Differentiable ℂ (smallDamping ε) := by unfold smallDamping; fun_prop
    have ht := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => f z * smallDamping ε z) (line x (-T)) (line y T) (hf.mul hdiff).differentiableOn
    simp only [line_re, line_im, smul_eq_mul] at ht
    exact ht.symm
  rw [sub_zero, zero_add, sub_eq_zero] at hz
  exact (mul_left_cancel₀ Complex.I_ne_zero hz).symm

theorem entire_integrable_strip_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : FiniteOrder f)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hix : Integrable (fun t => f (line x t))) (hiy : Integrable (fun t => f (line y t))) :
    (∫ t : ℝ, f (line x t)) = ∫ t : ℝ, f (line y t) := by
  have hlim (u : ℝ) (hu : |u| ≤ 1) (hi : Integrable (fun t => f (line u t))) :
      Tendsto (fun ε : ℝ => ∫ t : ℝ, f (line u t) * smallDamping ε (line u t))
        (𝓝[>] 0) (𝓝 (∫ t : ℝ, f (line u t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f (line u t)‖)
      ?_ ?_ hi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (smallDamping_integrable hf ho (show 0 < ε from hε) hu).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε₀ : 0 ≤ ε := (show 0 < ε from hε).le
      exact Eventually.of_forall fun t => by
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ((smallDamping_bound hε₀ hu t).trans ?_)
        exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · exact Eventually.of_forall fun t => by
        have hc : ContinuousAt (fun ε : ℝ => f (line u t) * smallDamping ε (line u t)) 0 := by
          unfold smallDamping
          fun_prop
        simpa only [smallDamping, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
          mul_one] using hc.continuousWithinAt.tendsto
  refine tendsto_nhds_unique (hlim x hx hix) ((hlim y hy hiy).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (smallDamping_shift hf ho hε hx hy).symm

end Selberg
