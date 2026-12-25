module

public import B0124.Gaussian.Tail
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace B0124

open MeasureTheory Real Set Filter Topology

theorem contDiff_one_smoothTransition : ContDiff ℝ 1 smoothTransition :=
  smoothTransition.contDiff (n := 1)

theorem differentiable_smoothTransition : Differentiable ℝ smoothTransition :=
  (contDiff_one_iff_deriv.1 contDiff_one_smoothTransition).1

theorem continuous_deriv_smoothTransition : Continuous (deriv smoothTransition) :=
  (contDiff_one_iff_deriv.1 contDiff_one_smoothTransition).2

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ∉ Icc 0 1) :
    deriv smoothTransition x = 0 := by
  rcases lt_or_ge x 0 with h | h
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds h] with y hy
      exact smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const]
  · have h1 : 1 < x := by
      by_contra h2
      exact hx ⟨h, not_lt.1 h2⟩
    have he : smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [eventually_gt_nhds h1] with y hy
      exact smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

theorem exists_bound_deriv_smoothTransition :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_smoothTransition.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact hC x hx
  · rw [deriv_smoothTransition_eq_zero hx, abs_zero]
    exact hC0

theorem integral_deriv_smoothTransition_comp {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∫ t, deriv smoothTransition ((z - t) / δ) / δ = 1 := by
  set g : ℝ → ℝ := fun t ↦ deriv smoothTransition ((z - t) / δ) / δ with hg
  have hs : ∀ t, t ∉ Icc (z - δ) z → g t = 0 := by
    intro t ht
    simp only [g]
    rw [deriv_smoothTransition_eq_zero, zero_div]
    rintro ⟨h0, h1⟩
    rw [le_div_iff₀ hδ, zero_mul] at h0
    rw [div_le_one hδ] at h1
    exact ht ⟨by linarith, by linarith⟩
  have hF : ∀ t, HasDerivAt (fun t ↦ -smoothTransition ((z - t) / δ)) (g t) t := by
    intro t
    have h1 := ((differentiable_smoothTransition ((z - t) / δ)).hasDerivAt).comp t
      (((hasDerivAt_id t).const_sub z).div_const δ)
    exact h1.neg.congr_deriv (by simp only [g]; ring)
  have hgc : Continuous g :=
    (continuous_deriv_smoothTransition.comp
      ((continuous_const.sub continuous_id).div_const δ)).div_const δ
  calc ∫ t, g t = ∫ t in Icc (z - δ) z, g t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ = ∫ t in (z - δ)..z, g t := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    _ = 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
          (hgc.intervalIntegrable _ _)]
        rw [show (z - (z - δ)) / δ = 1 by rw [sub_sub_cancel, div_self hδ.ne'], sub_self, zero_div,
          smoothTransition.zero, smoothTransition.one]
        ring

end B0124
