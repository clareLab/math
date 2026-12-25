module

public import SelbergOrthogonality.OscillationContour
public import SelbergOrthogonality.Scale
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Selberg

private theorem finiteOrder_dslope_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (ho : FiniteOrder F) : FiniteOrder (dslope F 0) := by
  obtain ⟨C,hC,d,hB⟩ := ho
  have hd : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr hF.differentiableOn)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let D := C+|K|+‖F 0‖+1
  refine ⟨D, by dsimp [D]; positivity, d, ?_⟩
  intro z
  have hpow : 1 ≤ (1+‖z‖)^d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hex : 1 ≤ exp (C*(1+‖z‖)^d) := one_le_exp_iff.mpr (by positivity)
  have hK' : 0 ≤ |K|+‖F 0‖+1 := by positivity
  have hbig : exp (C*(1+‖z‖)^d) * (1+(|K|+‖F 0‖+1)) ≤ exp (D*(1+‖z‖)^d) := by
    refine (mul_le_mul_of_nonneg_left
      (by simpa only [add_comm (1:ℝ)] using add_one_le_exp (|K|+‖F 0‖+1))
      (exp_pos (C*(1+‖z‖)^d)).le).trans ?_
    rw [← exp_add, exp_le_exp]
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hpow hK']
  by_cases hz : ‖z‖ ≤ 1
  · have hz' : z ∈ Metric.closedBall (0:ℂ) 1 := by simpa only [Metric.mem_closedBall, dist_zero_right]
      using hz
    have hmul := mul_le_mul_of_nonneg_right hex (show 0 ≤ 1+(|K|+‖F 0‖+1) by positivity)
    rw [one_mul] at hmul
    exact (hK z hz').trans ((le_abs_self _).trans ((by linarith [norm_nonneg (F 0)] :
      |K| ≤ 1+(|K|+‖F 0‖+1)).trans (hmul.trans hbig)))
  · have hz' : z ≠ 0 := fun h => hz (by simp [h])
    rw [dslope_of_ne F hz', slope_def_field, sub_zero, norm_div]
    refine (div_le_self (norm_nonneg _) (not_le.mp hz).le).trans ((norm_sub_le _ _).trans ?_)
    have hmul := mul_le_mul_of_nonneg_right hex hK'
    rw [one_mul] at hmul
    refine (add_le_add (hB z) (le_refl ‖F 0‖)).trans ((by nlinarith [abs_nonneg K] :
      exp (C*(1+‖z‖)^d)+‖F 0‖ ≤ exp (C*(1+‖z‖)^d) * (1+(|K|+‖F 0‖+1))).trans hbig)

theorem smoothing_kernel_strip_shift {F W : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hoF : FiniteOrder F)
    (hW : Differentiable ℂ W) (hoW : FiniteOrder W)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (hFx : Integrable (fun t => F (line x t) * W (line x t) / line x t))
    (hFy : Integrable (fun t => F (line y t) * W (line y t) / line y t))
    (hWx : Integrable (fun t => W (line x t) / line x t))
    (hWy : Integrable (fun t => W (line y t) / line y t)) :
    (∫ t : ℝ, F (line x t) * W (line x t) / line x t) =
      (∫ t : ℝ, F (line y t) * W (line y t) / line y t) +
        F 0*((∫ t : ℝ, W (line x t) / line x t) - (∫ t : ℝ, W (line y t) / line y t)) := by
  let G := fun z => dslope F 0 z * W z
  have hd : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr hF.differentiableOn)
  have he {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
      G (line u t) = F (line u t) * W (line u t) / line u t -
        F 0*(W (line u t) / line u t) := by
    unfold G
    have hn : line u t ≠ 0 := fun h => hu (by simpa using congrArg Complex.re h)
    rw [dslope_of_ne F hn, slope_def_field, sub_zero]
    ring
  have hi {u : ℝ} (hu : u ≠ 0)
      (h₁ : Integrable (fun t => F (line u t) * W (line u t) / line u t))
      (h₂ : Integrable (fun t => W (line u t) / line u t)) :
      Integrable (fun t => G (line u t)) := (h₁.sub (h₂.const_mul (F 0))).congr
        (Eventually.of_forall (fun t => (he hu t).symm))
  have hh := entire_integrable_strip_shift (hd.mul hW) ((finiteOrder_dslope_zero hF hoF).mul hoW)
    hx hy (hi hx₀ hFx hWx) (hi hy₀ hFy hWy)
  change (∫ t : ℝ, G (line x t)) = (∫ t : ℝ, G (line y t)) at hh
  simp_rw [he hx₀, he hy₀] at hh
  rw [integral_sub hFx (hWx.const_mul _), integral_sub hFy (hWy.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  linear_combination hh

end Selberg
