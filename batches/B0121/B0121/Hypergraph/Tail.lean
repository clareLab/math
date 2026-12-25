module

public import B0049.OneDim.Sector
public import B0049.Gaussian.Linear
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

theorem integral_max_sub_gaussianReal (t : ℝ) :
    ∫ s, max (s - t) 0 ∂gaussianReal 0 1 = phi t - t * tail t := by
  rw [integral_gaussianReal_eq]
  have e : (fun s ↦ phi s • max (s - t) 0) =
      (Ioi t).indicator (fun s ↦ s * phi s - t * phi s) := by
    ext s
    by_cases hs : t < s
    · rw [indicator_of_mem (mem_Ioi.2 hs), smul_eq_mul, max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (fun h ↦ hs (mem_Ioi.1 h)), smul_eq_mul,
        max_eq_right (by linarith), mul_zero]
  have h1 : IntegrableOn (fun s ↦ s * phi s) (Ioi t) := by
    simpa using (integrable_pow_mul_phi 1).integrableOn
  rw [e, integral_indicator measurableSet_Ioi, integral_sub h1
    (integrable_phi.const_mul t).integrableOn, integral_Ioi_mul_phi, integral_const_mul]
  rfl

theorem tail_three_fifths : 1 / 4 < tail (3 / 5) := by
  rw [tail_eq]
  have hle : ∫ s in (0 : ℝ)..3 / 5, phi s ≤ ∫ _ in (0 : ℝ)..3 / 5, phi 0 :=
    intervalIntegral.integral_mono_on (by norm_num) (continuous_phi.intervalIntegrable _ _)
      intervalIntegrable_const fun s _ ↦ phi_le s
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have h0 : phi 0 = (√(2 * π))⁻¹ := by simp [phi]
  have hs : 12 / 5 < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have h2 : (3 / 5 - 0) * phi 0 < 1 / 4 := by
    rw [h0, sub_zero, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  linarith

theorem exp_lt_sqrt_three_div_two : exp (-(9 / 50)) < √3 / 2 := by
  have h1 : 1 + 9 / 25 + (9 / 25) ^ 2 / 2 ≤ exp (9 / 25) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have h2 : exp (-(9 / 50)) ^ 2 * exp (9 / 25) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have h3 : (2 * exp (-(9 / 50))) ^ 2 < 3 := by
    nlinarith [mul_nonneg (sq_nonneg (exp (-(9 / 50)))) (sub_nonneg.2 h1)]
  have h4 : 2 * exp (-(9 / 50)) < √3 := (Real.lt_sqrt (by positivity)).2 h3
  linarith

theorem sqrt_two_pi_mul_phi (t : ℝ) : √(2 * π) * phi t = exp (-t ^ 2 / 2) := by
  have h : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [phi, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_max_inner_sub {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    ∫ g, max (⟪u, g⟫ - t) 0 ∂stdGaussian E = phi t - t * tail t := by
  have h := integral_comp_inner u (ψ := fun s ↦ max (s - t) 0)
    (by fun_prop : Continuous fun s : ℝ ↦ max (s - t) 0).stronglyMeasurable
  simp only [hu, one_mul] at h
  rw [h, integral_max_sub_gaussianReal]

theorem integrable_max_inner_sub (u : E) (t : ℝ) :
    Integrable (fun g ↦ max (⟪u, g⟫ - t) 0) (stdGaussian E) := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  exact ((hid.const_inner u).sub (integrable_const t)).pos_part

end B0121
