module

public import B0142.Gaussian.Linear
public import B0142.OneDim.Intervals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Nat

theorem integral_pow_four_gaussianReal : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h2 := integral_sq_gaussianReal
  rw [integral_gaussianReal_eq] at h2 ⊢
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * x ^ 2) x := fun x ↦ by
    simpa using hasDerivAt_pow 3 x
  have hv : ∀ x : ℝ, HasDerivAt (fun x ↦ -normalPDF x) (x * normalPDF x) x := fun x ↦ by
    have := (hasDerivAt_normalPDF x).neg
    rwa [neg_neg] at this
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ ↦ x ^ 3)
    (v := fun x ↦ -normalPDF x) (u' := fun x ↦ 3 * x ^ 2) (v' := fun x ↦ x * normalPDF x)
    (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    ((integrable_pow_mul_normalPDF 4).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply]
      ring))
    (((integrable_pow_mul_normalPDF 2).const_mul (-3)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply]
      ring))
    ((integrable_pow_mul_normalPDF 3).neg.congr (ae_of_all _ fun x ↦ by
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring))
  simp only [smul_eq_mul] at h2 ⊢
  have e1 : ∫ x, normalPDF x * x ^ 4 = ∫ x, x ^ 3 * (x * normalPDF x) := by
    congr 1
    funext x
    ring
  have e2 : ∫ x, 3 * x ^ 2 * -normalPDF x = -(3 * ∫ x, normalPDF x * x ^ 2) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1
    funext x
    ring
  rw [e1, key, e2, h2]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_pow_norm_mul_exp (k : ℕ) (b : ℝ) :
    Integrable (fun x ↦ ‖x‖ ^ k * exp (b * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  set β := |b| + 1 with hβ
  refine (hint.const_mul (k ! * exp (β ^ 2 / (4 * C)))).mono'
    (by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ k * exp (b * ‖x‖)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  set r := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg x
  have h1 : r ^ k ≤ k ! * exp r := by
    have := pow_div_factorial_le_exp _ hr0 k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : β * r ≤ β ^ 2 / (4 * C) + C * r ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (β - 2 * C * r)]
  have h4 : b * r ≤ |b| * r := mul_le_mul_of_nonneg_right (le_abs_self b) hr0
  have h2 : exp (b * r) * exp r ≤ exp (β ^ 2 / (4 * C)) * exp (C * r ^ 2) := by
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.2 (by rw [hβ] at h3; nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc r ^ k * exp (b * r) ≤ k ! * exp r * exp (b * r) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = k ! * (exp (b * r) * exp r) := by ring
    _ ≤ k ! * (exp (β ^ 2 / (4 * C)) * exp (C * r ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = k ! * exp (β ^ 2 / (4 * C)) * exp (C * r ^ 2) := by ring

theorem integrable_pow_norm (k : ℕ) : Integrable (fun x ↦ ‖x‖ ^ k) (stdGaussian E) :=
  (integrable_pow_norm_mul_exp k 0).congr (ae_of_all _ fun x ↦ by simp)

theorem integrable_inner_pow (v : E) (k : ℕ) :
    Integrable (fun x ↦ ⟪v, x⟫ ^ k) (stdGaussian E) := by
  refine ((integrable_pow_norm k).const_mul (‖v‖ ^ k)).mono'
    (by fun_prop : Continuous fun x : E ↦ ⟪v, x⟫ ^ k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) k

theorem integral_inner_sq (v : E) : ∫ x, ⟪v, x⟫ ^ 2 ∂stdGaussian E = ‖v‖ ^ 2 := by
  rw [integral_comp_inner v (ψ := fun t ↦ t ^ 2) (continuous_pow 2).stronglyMeasurable]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_sq_gaussianReal, mul_one]

theorem integral_inner_pow_four (v : E) : ∫ x, ⟪v, x⟫ ^ 4 ∂stdGaussian E = 3 * ‖v‖ ^ 4 := by
  rw [integral_comp_inner v (ψ := fun t ↦ t ^ 4) (continuous_pow 4).stronglyMeasurable]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_pow_four_gaussianReal]
  ring

theorem integral_inner_mul_inner (a b : E) :
    ∫ x, ⟪a, x⟫ * ⟪b, x⟫ ∂stdGaussian E = ⟪a, b⟫ := by
  have e : (fun x ↦ ⟪a, x⟫ * ⟪b, x⟫) =
      fun x ↦ 4⁻¹ * (⟪a + b, x⟫ ^ 2 - ⟪a - b, x⟫ ^ 2) := by
    funext x
    rw [inner_add_left, inner_sub_left]
    ring
  rw [e, integral_const_mul, integral_sub (integrable_inner_pow _ 2) (integrable_inner_pow _ 2),
    integral_inner_sq, integral_inner_sq, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem integral_inner_sq_mul_inner_sq (a b : E) :
    ∫ x, ⟪a, x⟫ ^ 2 * ⟪b, x⟫ ^ 2 ∂stdGaussian E = ‖a‖ ^ 2 * ‖b‖ ^ 2 + 2 * ⟪a, b⟫ ^ 2 := by
  have e : (fun x ↦ ⟪a, x⟫ ^ 2 * ⟪b, x⟫ ^ 2) =
      fun x ↦ 12⁻¹ * (⟪a + b, x⟫ ^ 4 + ⟪a - b, x⟫ ^ 4 - 2 * ⟪a, x⟫ ^ 4 - 2 * ⟪b, x⟫ ^ 4) := by
    funext x
    rw [inner_add_left, inner_sub_left]
    ring
  have i4 := fun v : E ↦ integrable_inner_pow v 4
  rw [e, integral_const_mul, integral_sub, integral_sub, integral_add, integral_const_mul,
    integral_const_mul, integral_inner_pow_four, integral_inner_pow_four, integral_inner_pow_four,
    integral_inner_pow_four]
  rotate_left
  any_goals first
    | exact i4 _
    | exact (i4 _).const_mul 2
    | exact (i4 _).add (i4 _)
    | exact ((i4 _).add (i4 _)).sub ((i4 _).const_mul 2)
  have hab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have hab' : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  have p1 : ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 := by ring
  have p2 : ‖a - b‖ ^ 4 = (‖a - b‖ ^ 2) ^ 2 := by ring
  rw [p1, p2, hab, hab']
  ring

end B0142
