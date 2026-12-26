module

public import B0129.GaussianPlane
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open B0070

theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  have h : MemLp id (k : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
  exact h.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun t ↦ by simp [norm_pow])

theorem integral_pow_gaussianReal_eq (k : ℕ) :
    ∫ t, t ^ k ∂gaussianReal 0 1 = ∫ t, t ^ k * phi t := by
  rw [integral_gaussianReal_eq]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]

theorem integral_pow_add_two_gaussianReal (k : ℕ) :
    ∫ t, t ^ (k + 2) ∂gaussianReal 0 1 = (k + 1) * ∫ t, t ^ k ∂gaussianReal 0 1 := by
  rw [integral_pow_gaussianReal_eq, integral_pow_gaussianReal_eq]
  have hd : ∀ t, HasDerivAt (fun t ↦ t ^ (k + 1) * phi t)
      ((k + 1) * (t ^ k * phi t) - t ^ (k + 2) * phi t) t := by
    intro t
    have := (hasDerivAt_pow (k + 1) t).mul (hasDerivAt_phi t)
    convert this using 1
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have i1 : Integrable (fun t ↦ (k + 1 : ℝ) * (t ^ k * phi t)) :=
    (integrable_pow_mul_phi k).const_mul _
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (i1.sub (integrable_pow_mul_phi (k + 2))) (integrable_pow_mul_phi (k + 1))
  rw [integral_sub i1 (integrable_pow_mul_phi (k + 2)), integral_const_mul] at h
  linarith

theorem integral_one_gaussianReal : ∫ _t : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
  simp

theorem integral_sq_gaussianReal : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := integral_pow_add_two_gaussianReal 0
  simp only [zero_add, pow_zero, Nat.cast_zero] at h
  rw [h, integral_one_gaussianReal]
  ring

theorem integral_pow_three_gaussianReal : ∫ t, t ^ 3 ∂gaussianReal 0 1 = 0 := by
  have h := integral_pow_add_two_gaussianReal 1
  simp only [pow_one, Nat.cast_one] at h
  rw [show (1 + 2 : ℕ) = 3 from rfl] at h
  rw [h, integral_id_gaussianReal]
  ring

theorem integral_pow_four_gaussianReal : ∫ t, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := integral_pow_add_two_gaussianReal 2
  rw [show (2 + 2 : ℕ) = 4 from rfl] at h
  rw [h, integral_sq_gaussianReal]
  norm_num

theorem integral_pow_five_gaussianReal : ∫ t, t ^ 5 ∂gaussianReal 0 1 = 0 := by
  have h := integral_pow_add_two_gaussianReal 3
  rw [show (3 + 2 : ℕ) = 5 from rfl] at h
  rw [h, integral_pow_three_gaussianReal]
  ring

theorem integral_pow_six_gaussianReal : ∫ t, t ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h := integral_pow_add_two_gaussianReal 4
  rw [show (4 + 2 : ℕ) = 6 from rfl] at h
  rw [h, integral_pow_four_gaussianReal]
  norm_num

theorem integrable_polynomial_gaussianReal (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    Integrable (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 +
      a₆ * t ^ 6) (gaussianReal 0 1) := by
  have i : ∀ (k : ℕ) (c : ℝ), Integrable (fun t : ℝ ↦ c * t ^ k) (gaussianReal 0 1) :=
    fun k c ↦ (integrable_pow_gaussianReal k).const_mul c
  have i1 : Integrable (fun t : ℝ ↦ a₁ * t) (gaussianReal 0 1) := by simpa using i 1 a₁
  exact (((((((integrable_const a₀).add i1).add (i 2 a₂)).add (i 3 a₃)).add (i 4 a₄)).add
    (i 5 a₅)).add (i 6 a₆))

theorem integral_polynomial_gaussianReal (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    ∫ t, (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6)
      ∂gaussianReal 0 1 = a₀ + a₂ + 3 * a₄ + 15 * a₆ := by
  have i : ∀ (k : ℕ) (c : ℝ), Integrable (fun t : ℝ ↦ c * t ^ k) (gaussianReal 0 1) :=
    fun k c ↦ (integrable_pow_gaussianReal k).const_mul c
  have i1 : Integrable (fun t : ℝ ↦ a₁ * t) (gaussianReal 0 1) := by simpa using i 1 a₁
  have j1 : Integrable (fun t : ℝ ↦ a₀ + a₁ * t) (gaussianReal 0 1) :=
    (integrable_const a₀).add i1
  have j2 : Integrable (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2) (gaussianReal 0 1) :=
    j1.add (i 2 a₂)
  have j3 : Integrable (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3)
      (gaussianReal 0 1) := j2.add (i 3 a₃)
  have j4 : Integrable (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
      (gaussianReal 0 1) := j3.add (i 4 a₄)
  have j5 : Integrable (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 +
      a₅ * t ^ 5) (gaussianReal 0 1) := j4.add (i 5 a₅)
  rw [integral_add j5 (i 6 a₆), integral_add j4 (i 5 a₅), integral_add j3 (i 4 a₄),
    integral_add j2 (i 3 a₃), integral_add j1 (i 2 a₂), integral_add (integrable_const a₀) i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal,
    integral_pow_three_gaussianReal, integral_pow_four_gaussianReal,
    integral_pow_five_gaussianReal, integral_pow_six_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem integral_abs_sq_sub_one_gaussianReal :
    ∫ t, |t ^ 2 - 1| ∂gaussianReal 0 1 = 4 * phi 1 := by
  have e : ∀ t : ℝ, |t ^ 2 - 1| =
      (t ^ 2 - 1) + 2 * (Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - t ^ 2) t := by
    intro t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      rw [indicator_of_mem ht, abs_of_nonpos (by linarith)]
      ring
    · have : 1 < t ^ 2 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h <;> nlinarith
      rw [indicator_of_notMem ht, abs_of_pos (by linarith)]
      ring
  simp_rw [e]
  have i0 : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have i2 : Integrable (fun t ↦ 2 * (Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - t ^ 2) t)
      (gaussianReal 0 1) :=
    (((integrable_const 1).sub (integrable_pow_gaussianReal 2)).indicator
      measurableSet_Icc).const_mul 2
  have h0 : ∫ t, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1),
      integral_sq_gaussianReal, integral_one_gaussianReal]
    ring
  have e2 : (fun t ↦ phi t • (Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - t ^ 2) t) =
      (Icc (-1 : ℝ) 1).indicator (fun t ↦ (1 - t ^ 2) * phi t) := by
    funext t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht, mul_comm]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t ↦ t * phi t) ((1 - t ^ 2) * phi t) t := by
    intro t _
    have := (hasDerivAt_id' t).mul (hasDerivAt_phi t)
    convert this using 1
    ring
  have hc : Continuous fun t : ℝ ↦ (1 - t ^ 2) * phi t :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).mul continuous_phi
  have h1 : ∫ t, (Icc (-1 : ℝ) 1).indicator (fun t ↦ 1 - t ^ 2) t ∂gaussianReal 0 1 =
      2 * phi 1 := by
    rw [integral_gaussianReal_eq, e2, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), phi_neg]
    ring
  rw [integral_add i0 i2, h0, integral_const_mul, h1]
  ring

theorem integrable_sq_sub_one_mul_comp (ρ s : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - 1) * ((ρ * q.1 + s * q.2) ^ 2 - 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have P := integrable_polynomial_gaussianReal
  have I0 := (P 1 0 (-(ρ ^ 2) - 1) 0 (ρ ^ 2) 0 0).mul_prod
    (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
  have I1 := (P 0 (-(2 * ρ * s)) 0 (2 * ρ * s) 0 0 0).mul_prod
    (show Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) by
      simpa using integrable_pow_gaussianReal 1)
  have I2 := (P (-(s ^ 2)) 0 (s ^ 2) 0 0 0 0).mul_prod (integrable_pow_gaussianReal 2)
  refine ((I0.add I1).add I2).congr (ae_of_all _ fun q ↦ ?_)
  simp only [Pi.add_apply]
  ring

theorem integral_sq_sub_one_mul_comp {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∫ q, (q.1 ^ 2 - 1) * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 * ρ ^ 2 := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [integral_prod _ (integrable_sq_sub_one_mul_comp ρ (√(1 - ρ ^ 2)))]
  dsimp only
  have inner : ∀ y : ℝ, ∫ z, (y ^ 2 - 1) * ((ρ * y + √(1 - ρ ^ 2) * z) ^ 2 - 1)
      ∂gaussianReal 0 1 = ρ ^ 2 * (y ^ 2 - 1) ^ 2 := by
    intro y
    have e : (fun z : ℝ ↦ (y ^ 2 - 1) * ((ρ * y + √(1 - ρ ^ 2) * z) ^ 2 - 1)) = fun z ↦
        (y ^ 2 - 1) * (ρ ^ 2 * y ^ 2 - 1) + (y ^ 2 - 1) * (2 * ρ * √(1 - ρ ^ 2) * y) * z +
          (y ^ 2 - 1) * √(1 - ρ ^ 2) ^ 2 * z ^ 2 + 0 * z ^ 3 + 0 * z ^ 4 + 0 * z ^ 5 +
          0 * z ^ 6 := by
      funext z
      ring
    rw [e, integral_polynomial_gaussianReal, hs]
    ring
  simp only [inner]
  have e : (fun y : ℝ ↦ ρ ^ 2 * (y ^ 2 - 1) ^ 2) = fun y ↦
      ρ ^ 2 + 0 * y + (-(2 * ρ ^ 2)) * y ^ 2 + 0 * y ^ 3 + ρ ^ 2 * y ^ 4 + 0 * y ^ 5 +
        0 * y ^ 6 := by
    funext y
    ring
  rw [e, integral_polynomial_gaussianReal]
  ring

end B0129
