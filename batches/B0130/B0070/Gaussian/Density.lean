module

public import B0070.Gaussian.Projection
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def gaussianDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((√(2 * π)) ^ n)⁻¹ * exp (-‖x‖ ^ 2 / 2)

theorem gaussianDensity_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < gaussianDensity n x := by
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  unfold gaussianDensity
  positivity

theorem continuous_gaussianDensity : Continuous (gaussianDensity n) := by
  unfold gaussianDensity
  fun_prop

theorem integral_exp_neg_mul_sq_norm_add {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), exp (-b * ‖x‖ ^ 2 + ⟪w, x⟫) =
      (π / b) ^ ((n : ℝ) / 2) * exp (‖w‖ ^ 2 / (4 * b)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa using hb) 1 w
  simp only [Fintype.card_fin, one_pow, one_mul] at h
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  push_cast
  rw [h, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem integrable_exp_neg_mul_sq_norm_add {b : ℝ} (hb : 0 < b) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ exp (-b * ‖x‖ ^ 2 + ⟪w, x⟫)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa using hb) 1 w
  have h2 := h.norm
  refine h2.congr (ae_of_all _ fun x ↦ ?_)
  simp only [one_mul]
  rw [show -(b : ℂ) * (‖x‖ : ℂ) ^ 2 + ((⟪w, x⟫ : ℝ) : ℂ) =
    ((-b * ‖x‖ ^ 2 + ⟪w, x⟫ : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

theorem sqrt_two_pi_pow : (√(2 * π)) ^ n = (π / (1 / 2)) ^ ((n : ℝ) / 2) := by
  rw [show π / (1 / 2) = 2 * π by ring, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem integral_gaussianDensity : ∫ x, gaussianDensity n x = 1 := by
  unfold gaussianDensity
  rw [integral_const_mul]
  have h := integral_exp_neg_mul_sq_norm_add (n := n) (b := 1 / 2) (by norm_num) 0
  simp only [inner_zero_left, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, exp_zero, mul_one] at h
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ exp (-‖x‖ ^ 2 / 2)) =
    fun x ↦ exp (-(1 / 2) * ‖x‖ ^ 2) from funext fun x ↦ by ring_nf, h, ← sqrt_two_pi_pow]
  have : 0 < √(2 * π) ^ n := by positivity
  field_simp

theorem integrable_gaussianDensity : Integrable (gaussianDensity n) := by
  have h := (integrable_exp_neg_mul_sq_norm_add (n := n) (b := 1 / 2) (by norm_num) 0).const_mul
    ((√(2 * π)) ^ n)⁻¹
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [inner_zero_left, add_zero, gaussianDensity]
  ring_nf

theorem stdGaussian_eq_withDensity : γ[n] =
    volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity n x)) := by
  set μ := volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal (gaussianDensity n x))
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianDensity n x).toNNReal) :=
    continuous_gaussianDensity.measurable.real_toNNReal
  have : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_gaussianDensity
        (ae_of_all _ fun x ↦ (gaussianDensity_pos x).le), integral_gaussianDensity,
      ENNReal.ofReal_one]
  refine (Measure.ext_of_charFun (funext fun t ↦ ?_)).symm
  rw [charFun_stdGaussian, charFun_apply]
  have h1 : ∫ x, Complex.exp (⟪x, t⟫ * Complex.I) ∂μ =
      ∫ x, (gaussianDensity n x : ℂ) * Complex.exp (⟪x, t⟫ * Complex.I) := by
    rw [show μ = volume.withDensity (fun x ↦ ((gaussianDensity n x).toNNReal : ℝ≥0∞)) from rfl,
      integral_withDensity_eq_integral_smul hmeas]
    congr 1
    ext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianDensity_pos x).le, Complex.real_smul]
  rw [h1]
  have h2 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t
  simp only [Fintype.card_fin] at h2
  have h3 : ∀ x : EuclideanSpace ℝ (Fin n), (gaussianDensity n x : ℂ) *
      Complex.exp (⟪x, t⟫ * Complex.I) = (((√(2 * π)) ^ n)⁻¹ : ℝ) *
        Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [gaussianDensity]
    push_cast
    rw [mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2
    ring
  simp_rw [h3]
  rw [integral_const_mul, h2, sqrt_two_pi_pow, Complex.ofReal_inv,
    Complex.ofReal_cpow (by positivity)]
  have h4 : ((π / (1 / 2) : ℝ) : ℂ) ^ (((n : ℝ) / 2 : ℝ) : ℂ) =
      ((π : ℂ) / (1 / 2)) ^ ((n : ℂ) / 2) := by
    push_cast
    rfl
  rw [h4]
  have h5 : ((π : ℂ) / (1 / 2)) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exfalso
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact this (by simp at h)
  rw [← mul_assoc, inv_mul_cancel₀ h5, one_mul]
  congr 1
  rw [Complex.I_sq]
  ring

theorem integral_stdGaussian_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x, f x ∂γ[n] = ∫ x, gaussianDensity n x • f x := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianDensity n x).toNNReal) :=
    continuous_gaussianDensity.measurable.real_toNNReal
  rw [stdGaussian_eq_withDensity,
    show (fun x ↦ ENNReal.ofReal (gaussianDensity n x)) =
      fun x ↦ ((gaussianDensity n x).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hmeas]
  congr 1
  ext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianDensity_pos x).le]

theorem integrable_stdGaussian_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Integrable f (γ[n]) ↔
      Integrable (fun x ↦ gaussianDensity n x * f x) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianDensity n x).toNNReal) :=
    continuous_gaussianDensity.measurable.real_toNNReal
  rw [stdGaussian_eq_withDensity,
    show (fun x ↦ ENNReal.ofReal (gaussianDensity n x)) =
      fun x ↦ ((gaussianDensity n x).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul hmeas]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianDensity_pos x).le, smul_eq_mul]

theorem gaussianDensity_mul_exp (β : ℝ) (w x : EuclideanSpace ℝ (Fin n)) :
    gaussianDensity n x * exp (⟪w, x⟫ + β * ‖x‖ ^ 2) =
      ((√(2 * π)) ^ n)⁻¹ * exp (-(1 / 2 - β) * ‖x‖ ^ 2 + ⟪w, x⟫) := by
  rw [gaussianDensity, mul_assoc, ← exp_add]
  congr 2
  ring

theorem integrable_exp_inner_add_sq {β : ℝ} (hβ : β < 1 / 2) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ exp (⟪w, x⟫ + β * ‖x‖ ^ 2)) (γ[n]) := by
  rw [integrable_stdGaussian_iff]
  simp_rw [gaussianDensity_mul_exp]
  exact (integrable_exp_neg_mul_sq_norm_add (by linarith) w).const_mul _

theorem integral_exp_inner_add_sq {β : ℝ} (hβ : β < 1 / 2) (w : EuclideanSpace ℝ (Fin n)) :
    ∫ x, exp (⟪w, x⟫ + β * ‖x‖ ^ 2) ∂γ[n] =
      ((√(1 - 2 * β)) ^ n)⁻¹ * exp (‖w‖ ^ 2 / (2 * (1 - 2 * β))) := by
  rw [integral_stdGaussian_eq]
  simp_rw [smul_eq_mul, gaussianDensity_mul_exp]
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm_add (by linarith) w]
  have hb : 0 < 1 / 2 - β := by linarith
  have h1 : (π / (1 / 2 - β)) ^ ((n : ℝ) / 2) = (√(2 * π)) ^ n * ((√(1 - 2 * β)) ^ n)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by linarith), ← Real.inv_rpow (by linarith),
      ← Real.mul_rpow (by positivity) (inv_nonneg.2 (by linarith))]
    congr 1
    · field_simp
    · ring
  rw [h1]
  have : 0 < √(2 * π) ^ n := by positivity
  have h2 : ‖w‖ ^ 2 / (4 * (1 / 2 - β)) = ‖w‖ ^ 2 / (2 * (1 - 2 * β)) := by
    congr 1
    ring
  rw [h2]
  field_simp

theorem integrable_exp_mul_sq_norm {β : ℝ} (hβ : β < 1 / 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ exp (β * ‖x‖ ^ 2))
      (γ[n]) := by
  simpa using integrable_exp_inner_add_sq hβ 0

end B0070
