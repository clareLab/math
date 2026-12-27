module

public import Mathlib

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma norm_exp_sub_exp_le (a b : ℂ) :
    ‖cexp a - cexp b‖ ≤ max ‖cexp a‖ ‖cexp b‖ * ‖a - b‖ := by
  let g : ℝ → ℂ := fun s => cexp (b + s * (a - b))
  have hd : ∀ s : ℝ, HasDerivAt g (cexp (b + s * (a - b)) * (a - b)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => b + (s : ℂ) * (a - b)) (a - b) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (a - b)).const_add b
    exact h1.cexp
  have hb : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖cexp (b + s * (a - b)) * (a - b)‖ ≤ max ‖cexp a‖ ‖cexp b‖ * ‖a - b‖ := by
    intro s hs
    rw [norm_mul]
    gcongr
    rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
    have hre : (b + s * (a - b)).re = (1 - s) * b.re + s * a.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
      ring
    rw [hre]
    have h0 : 0 ≤ s := hs.1
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    rcases le_total a.re b.re with hab | hab
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith))
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith))
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun s _ => (hd s).hasDerivWithinAt) hb
  simpa [g] using this

lemma norm_log_one_add_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - Complex.log (1 + v)‖ ≤ 2 * ‖u - v‖ := by
  have hs : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2), 1 + w ∈ slitPlane := by
    intro w hw
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    linarith
  have hd : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      HasDerivAt (fun w => Complex.log (1 + w)) (1 + w)⁻¹ w := by
    intro w hw
    have := (Complex.hasDerivAt_log (hs w hw)).comp w ((hasDerivAt_id w).const_add 1)
    simpa [Function.comp_def] using this
  have hb : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖deriv (fun w => Complex.log (1 + w)) w‖ ≤ 2 := by
    intro w hw
    rw [(hd w hw).deriv, norm_inv]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have h1 : 1 / 2 ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hd w hw).differentiableAt) hb
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hv)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)
  simpa using this

lemma log_two_add_abs_sub_le (a b : ℝ) :
    Real.log (2 + |a - b|) ≤ Real.log (2 + |a|) + Real.log (2 + |b|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have := abs_sub a b
  nlinarith [abs_nonneg a, abs_nonneg b]

lemma log_mul_two_add_le {q q' : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (a b : ℝ) :
    Real.log (q * q' * (2 + |a - b|)) ≤ Real.log (q * (2 + |a|)) + Real.log (q' * (2 + |b|)) := by
  have h0 : 0 < q := by linarith
  have h0' : 0 < q' := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have := log_two_add_abs_sub_le a b
  linarith

lemma log_mul_two_add_add_le {q q' : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (a b : ℝ) :
    Real.log (q * q' * (2 + |a + b|)) ≤ Real.log (q * (2 + |a|)) + Real.log (q' * (2 + |b|)) := by
  have := log_mul_two_add_le hq hq' a (-b)
  simpa using this

end Selberg.Reflection
