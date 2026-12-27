module

public import B0142.Expansion.Pointwise
public import B0142.Gaussian.Moments
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem integrable_one_add_pow_mul_exp (k : ℕ) (b : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖) ^ k * exp (b * ‖y‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (((integrable_pow_norm_mul_exp 0 b).add (integrable_pow_norm_mul_exp k b)).const_mul
    (2 ^ k)).mono' (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖y‖) ^ k * exp (b * ‖y‖)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr := norm_nonneg y
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hk := pow_nonneg hr k
  have h : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ k) := by
    rcases le_total ‖y‖ 1 with h1 | h1
    · calc (1 + ‖y‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + ‖y‖ ^ k) := by nlinarith
    · calc (1 + ‖y‖) ^ k ≤ (2 * ‖y‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖y‖ ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + ‖y‖ ^ k) := by nlinarith
  simp only [Pi.add_apply, pow_zero, one_mul]
  calc (1 + ‖y‖) ^ k * exp (b * ‖y‖) ≤ 2 ^ k * (1 + ‖y‖ ^ k) * exp (b * ‖y‖) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = 2 ^ k * (exp (b * ‖y‖) + ‖y‖ ^ k * exp (b * ‖y‖)) := by ring

theorem exp_two_lt_eight : exp 2 < 8 := by
  have h1 := exp_one_lt_d9
  have h : exp 2 = exp 1 * exp 1 := by
    rw [← exp_add]
    norm_num
  rw [h]
  nlinarith [exp_pos 1]

theorem one_add_le_envelope {r : ℝ} (hr : 0 ≤ r) :
    1 + r ≤ (1 + r) ^ 3 * exp (2 * r) ∧ (1 + r) ^ 2 ≤ (1 + r) ^ 3 * exp (2 * r) := by
  have h1 : 1 ≤ exp (2 * r) := one_le_exp (by linarith)
  have h2 : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [sq_nonneg (1 + r)]
  have h3 : 1 + r ≤ (1 + r) ^ 2 := by nlinarith
  have h4 : (1 + r) ^ 3 ≤ (1 + r) ^ 3 * exp (2 * r) :=
    le_mul_of_one_le_right (by positivity) h1
  exact ⟨by linarith, by linarith⟩

theorem cubic_le_envelope {r : ℝ} (hr : 0 ≤ r) :
    (2 * r + 2) ^ 3 * exp (2 * r + 2) + (4 * r + 2) + (2 * r ^ 2 + 2) ≤
      70 * ((1 + r) ^ 3 * exp (2 * r)) := by
  obtain ⟨h1, h2⟩ := one_add_le_envelope hr
  have he : exp (2 * r + 2) ≤ 8 * exp (2 * r) := by
    rw [exp_add]
    nlinarith [exp_two_lt_eight, exp_pos (2 * r)]
  have hc : (2 * r + 2) ^ 3 = 8 * (1 + r) ^ 3 := by ring
  have h3 : (2 * r + 2) ^ 3 * exp (2 * r + 2) ≤ 64 * ((1 + r) ^ 3 * exp (2 * r)) := by
    rw [hc]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + r) 3]
  nlinarith

theorem square_le_envelope {r : ℝ} (hr : 0 ≤ r) :
    4 * r + (2 * ((2 * r + 2) ^ 2 * exp (2 * r + 2)) + 4) ≤ 72 * ((1 + r) ^ 3 * exp (2 * r)) := by
  obtain ⟨h1, h2⟩ := one_add_le_envelope hr
  have he : exp (2 * r + 2) ≤ 8 * exp (2 * r) := by
    rw [exp_add]
    nlinarith [exp_two_lt_eight, exp_pos (2 * r)]
  have hc : (2 * r + 2) ^ 2 = 4 * (1 + r) ^ 2 := by ring
  have h3 : (2 * r + 2) ^ 2 * exp (2 * r + 2) ≤ 32 * ((1 + r) ^ 2 * exp (2 * r)) := by
    rw [hc]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + r) 2]
  have h4 : (1 + r) ^ 2 * exp (2 * r) ≤ (1 + r) ^ 3 * exp (2 * r) := by
    have : (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [sq_nonneg (1 + r)]
    exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  nlinarith

theorem tendsto_div_pow_four {ψ : ℝ → ℝ}
    (hψ : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) {u : ℝ → ℝ} {L : ℝ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t ↦ ψ (1 + t ^ 2 * u t) / t ^ 4) (𝓝[>] 0) (𝓝 (L ^ 2 / 2)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h1 : Tendsto (fun t ↦ u t ^ 2 / 2) (𝓝[>] 0) (𝓝 (L ^ 2 / 2)) := (hu.pow 2).div_const 2
  have hsmall : Tendsto (fun t ↦ t ^ 2 * u t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.pow 2).mul hu
  have hb : Tendsto (fun t ↦ 4 * (t ^ 2 * |u t| ^ 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.pow 2).mul (hu.abs.pow 3)).const_mul 4
  have h2 : Tendsto (fun t ↦ ψ (1 + t ^ 2 * u t) / t ^ 4 - u t ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin, hsmall.eventually (Metric.closedBall_mem_nhds 0
      (by norm_num : (0 : ℝ) < 1 / 2))] with t htp hts
    have htp' : 0 < t := htp
    rw [Real.dist_eq, sub_zero] at hts
    have hs := hψ (1 + t ^ 2 * u t) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at hs
    have ht4 : 0 < t ^ 4 := by positivity
    have e : ψ (1 + t ^ 2 * u t) / t ^ 4 - u t ^ 2 / 2 =
        (ψ (1 + t ^ 2 * u t) - (t ^ 2 * u t) ^ 2 / 2) / t ^ 4 := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos ht4, div_le_iff₀ ht4]
    calc |ψ (1 + t ^ 2 * u t) - (t ^ 2 * u t) ^ 2 / 2| ≤ 4 * |t ^ 2 * u t| ^ 3 := hs
      _ = 4 * (t ^ 2 * |u t| ^ 3) * t ^ 4 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
          ring
  simpa using h2.add h1

end B0142
