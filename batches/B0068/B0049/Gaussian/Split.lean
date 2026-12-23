module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    stdGaussian E = ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)).map
      (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 • e + (p.2 : E)) := by
  set W := (ℝ ∙ e)ᗮ
  have hm : Measurable (fun p : ℝ × W ↦ p.1 • e + (p.2 : E)) := by fun_prop
  have : IsProbabilityMeasure (((gaussianReal 0 1).prod (stdGaussian W)).map
      (fun p : ℝ × W ↦ p.1 • e + (p.2 : E))) := inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have key : ∀ p : ℝ × W, Complex.exp (⟪p.1 • e + (p.2 : E), ξ⟫ * Complex.I) =
      Complex.exp (⟪e, ξ⟫ * p.1 * Complex.I) *
        Complex.exp (⟪p.2, W.orthogonalProjectionOnto ξ⟫ * Complex.I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    push_cast
    ring_nf
  simp_rw [key]
  rw [integral_prod_mul (fun t : ℝ ↦ Complex.exp (⟪e, ξ⟫ * t * Complex.I))
    (fun w : W ↦ Complex.exp (⟪w, W.orthogonalProjectionOnto ξ⟫ * Complex.I)),
    ← charFun_apply_real, ← charFun_apply, charFun_gaussianReal, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h1 := (ℝ ∙ e).norm_sq_eq_add_norm_sq_starProjection ξ
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) he, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs] at h1
  have h2 : ‖W.orthogonalProjectionOnto ξ‖ = ‖W.starProjection ξ‖ := rfl
  have h3 : ((‖ξ‖ : ℝ) : ℂ) ^ 2 =
      ((⟪e, ξ⟫ : ℝ) : ℂ) ^ 2 + ((‖W.orthogonalProjectionOnto ξ‖ : ℝ) : ℂ) ^ 2 := by
    rw [h2]
    exact_mod_cast h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub]
  linear_combination (-1 / 2 : ℂ) * h3

theorem integral_split (e : E) (he : ‖e‖ = 1) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} (hf : Integrable f (stdGaussian E)) :
    ∫ x, f x ∂stdGaussian E =
      ∫ w : (ℝ ∙ e)ᗮ, ∫ t, f (t • e + w) ∂gaussianReal 0 1 ∂stdGaussian (ℝ ∙ e)ᗮ ∧
    ∫ x, f x ∂stdGaussian E =
      ∫ t, ∫ w : (ℝ ∙ e)ᗮ, f (t • e + w) ∂stdGaussian (ℝ ∙ e)ᗮ ∂gaussianReal 0 1 := by
  have hm : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 • e + (p.2 : E)) := by fun_prop
  rw [stdGaussian_split e he] at hf ⊢
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable] at hf
  exact ⟨integral_prod_symm _ hf, integral_prod _ hf⟩

end B0049
