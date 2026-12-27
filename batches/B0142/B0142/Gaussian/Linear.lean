module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem map_inner_stdGaussian (v : E) :
    (stdGaussian E).map (fun x ↦ ⟪v, x⟫) = (gaussianReal 0 1).map (fun t ↦ ‖v‖ * t) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  have hc : (fun x ↦ ⟪v, x⟫) = ⇑(innerSL ℝ v) := by
    ext x
    simp
  rw [hc, h, gaussianReal_map_const_mul, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian, innerSL_apply_norm, mul_zero, mul_one,
    Real.toNNReal_of_nonneg (sq_nonneg _)]

theorem integral_comp_inner (v : E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} (hψ : StronglyMeasurable ψ) :
    ∫ x, ψ ⟪v, x⟫ ∂stdGaussian E = ∫ t, ψ (‖v‖ * t) ∂gaussianReal 0 1 := by
  have h1 : ∫ x, ψ ⟪v, x⟫ ∂stdGaussian E =
      ∫ y, ψ y ∂(stdGaussian E).map (fun x ↦ ⟪v, x⟫) :=
    (integral_map (by fun_prop) hψ.aestronglyMeasurable).symm
  have h2 : ∫ y, ψ y ∂(gaussianReal 0 1).map (fun t ↦ ‖v‖ * t) =
      ∫ t, ψ (‖v‖ * t) ∂gaussianReal 0 1 :=
    integral_map (by fun_prop) hψ.aestronglyMeasurable
  rw [h1, map_inner_stdGaussian, h2]

theorem integrable_comp_inner_iff (v : E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} (hψ : StronglyMeasurable ψ) :
    Integrable (fun x ↦ ψ ⟪v, x⟫) (stdGaussian E) ↔
      Integrable (fun t ↦ ψ (‖v‖ * t)) (gaussianReal 0 1) := by
  have h1 := integrable_map_measure (μ := stdGaussian E) (f := fun x ↦ ⟪v, x⟫)
    hψ.aestronglyMeasurable (by fun_prop)
  have h2 := integrable_map_measure (μ := gaussianReal 0 1) (f := fun t ↦ ‖v‖ * t)
    hψ.aestronglyMeasurable (by fun_prop)
  rw [map_inner_stdGaussian] at h1
  exact h1.symm.trans h2

end B0142
