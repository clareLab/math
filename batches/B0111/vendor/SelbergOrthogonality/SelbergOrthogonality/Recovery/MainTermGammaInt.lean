module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Selberg

theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem integrableOn_gamma_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-(b * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := b) (by linarith)
    one_pos hb
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

theorem norm_gamma_kernel {w r : ℂ} {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (w - 1) * Complex.exp (-(r * u))‖ = u ^ (w.re - 1) * Real.exp (-(r.re * u)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
  simp [Complex.mul_re]

theorem continuousOn_gamma_kernel (w r : ℂ) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ (w - 1) * Complex.exp (-(r * u))) (Ioi 0) := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  exact (Complex.continuousAt_ofReal_cpow_const u (w - 1) (Or.inr (ne_of_gt hu))).mul
    (by fun_prop)

theorem integrableOn_cgamma_kernel {w r : ℂ} (hw : 0 < w.re) (hr : 0 < r.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (w - 1) * Complex.exp (-(r * u))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_gamma_kernel hw hr)
    ((continuousOn_gamma_kernel w r).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun u hu => le_of_eq (norm_gamma_kernel hu))

theorem integral_cgamma_kernel {w r : ℂ} (hw : 0 < w.re) (hr : 0 < r.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-(r * u)) =
      (1 / r) ^ w * Complex.Gamma w := by
  set U : Set ℂ := {r | 0 < r.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set F : ℂ → ℂ := fun r => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-(r * u))
    with hF
  set G : ℂ → ℂ := fun r => (1 / r) ^ w * Complex.Gamma w with hG
  have hFd : DifferentiableOn ℂ F U := by
    intro r₀ hr₀
    have hr₀' : 0 < r₀.re := hr₀
    set b := r₀.re / 2 with hb
    have hb0 : 0 < b := by positivity
    have hball : Metric.ball r₀ b ∈ 𝓝 r₀ := Metric.ball_mem_nhds _ hb0
    have hre : ∀ r ∈ Metric.ball r₀ b, b < r.re := by
      intro r hr
      rw [Metric.mem_ball, dist_eq_norm] at hr
      have h1 := Complex.abs_re_le_norm (r - r₀)
      rw [Complex.sub_re] at h1
      have := (abs_lt.mp (h1.trans_lt hr)).1
      linarith
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun r u => (u : ℂ) ^ (w - 1) * Complex.exp (-(r * u)))
      (F' := fun r u => (u : ℂ) ^ (w - 1) * (-(u : ℂ) * Complex.exp (-(r * u))))
      (bound := fun u => u ^ (w.re + 1 - 1) * Real.exp (-(b * u))) hball
      (Eventually.of_forall fun r =>
        (continuousOn_gamma_kernel w r).aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_cgamma_kernel hw hr₀')
      (by
        refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
        refine ContinuousAt.continuousWithinAt ?_
        exact (Complex.continuousAt_ofReal_cpow_const u (w - 1) (Or.inr (ne_of_gt hu))).mul
          (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu r hr => by
        have hu' : (0 : ℝ) < u := hu
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu'.le,
          Complex.norm_cpow_eq_rpow_re_of_pos hu', Complex.norm_exp]
        have h1 : (-(r * (u : ℂ))).re = -(r.re * u) := by simp [Complex.mul_re]
        rw [h1, show w.re + 1 - 1 = (w.re - 1) + 1 by ring, Real.rpow_add hu', Real.rpow_one]
        have h2 : Real.exp (-(r.re * u)) ≤ Real.exp (-(b * u)) := by
          gcongr
          exact (hre r hr).le
        have h3 : 0 ≤ u ^ (w.re - 1) * u := by positivity
        calc u ^ (w.re - 1) * (u * Real.exp (-(r.re * u)))
            = u ^ (w.re - 1) * u * Real.exp (-(r.re * u)) := by ring
          _ ≤ u ^ (w.re - 1) * u * Real.exp (-(b * u)) := by gcongr))
      (integrableOn_gamma_kernel (by linarith) hb0)
      (ae_of_all _ fun u r _ => by
        have hd : HasDerivAt (fun y : ℂ => -(y * u)) (-(1 * (u : ℂ))) r :=
          ((hasDerivAt_id' r).mul_const (u : ℂ)).neg
        have := hd.cexp.const_mul ((u : ℂ) ^ (w - 1))
        convert this using 1
        ring)
    exact key.2.differentiableAt.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := by
    intro r hr
    have hr' : 0 < r.re := hr
    have hr0 : r ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hr'; exact lt_irrefl _ hr'
    have hslit : 1 / r ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      rw [one_div, Complex.inv_re]
      exact div_pos hr' (Complex.normSq_pos.mpr hr0)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul_const ?_ _
    exact ((differentiableAt_const _).div differentiableAt_id hr0).cpow
      (differentiableAt_const _) hslit
  have h1U : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.mp hV
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hεV ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    · simp only [hF, hG]
      exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hw (by positivity)
  have hEq := (hFd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    (hGd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected h1U hfreq
  exact hEq hr

end Selberg
