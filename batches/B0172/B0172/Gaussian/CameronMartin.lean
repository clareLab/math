module

public import B0172.Gaussian.DensityIntegral

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem gaussianDensity_sub (h x : EuclideanSpace ℝ (Fin n)) :
    gaussianDensity n (x - h) = gaussianDensity n x * exp (⟪h, x⟫ - ‖h‖ ^ 2 / 2) := by
  rw [gaussianDensity, gaussianDensity, mul_assoc, ← exp_add, norm_sub_sq_real,
    real_inner_comm x h]
  congr 2
  ring

theorem integral_comp_add_stdGaussian (h : EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, F (x + h) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, F x * exp (⟪h, x⟫ - ‖h‖ ^ 2 / 2) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [integral_stdGaussian_eq, integral_stdGaussian_eq]
  have e : (fun x ↦ gaussianDensity n x • F (x + h)) =
      fun x ↦ (fun y ↦ gaussianDensity n (y - h) • F y) (x + h) := by
    funext x
    simp only [add_sub_cancel_right]
  rw [e, integral_add_right_eq_self (fun y ↦ gaussianDensity n (y - h) • F y) h]
  congr 1
  funext x
  rw [gaussianDensity_sub, smul_eq_mul, smul_eq_mul]
  ring

end B0172
