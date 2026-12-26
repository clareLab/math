module

public import B0070.Gaussian.Projection
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

theorem integral_mul_mul_phi_eq {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    {M M' : ℝ} (hg : ∀ t, |g t| ≤ M) (hg' : ∀ t, |g' t| ≤ M') :
    ∫ t, t * g t * phi t = ∫ t, g' t * phi t := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hg'm : Measurable g' := by
    have : g' = deriv g := funext fun t ↦ (hd t).deriv.symm
    rw [this]
    exact measurable_deriv g
  have h1 : Integrable (fun t ↦ t * phi t) := by simpa using integrable_pow_mul_phi 1
  have hi1 : Integrable (g * fun t ↦ -(t * phi t)) := by
    refine (h1.neg.bdd_mul (c := M) hgc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_))
    rw [Real.norm_eq_abs]
    exact hg t
  have hi2 : Integrable (g' * phi) := by
    refine integrable_phi.bdd_mul (c := M') hg'm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hg' t
  have hi3 : Integrable (g * phi) := by
    refine integrable_phi.bdd_mul (c := M) hgc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hg t
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := phi) (u' := g')
    (v' := fun t ↦ -(t * phi t)) (fun t _ ↦ hd t) (fun t _ ↦ hasDerivAt_phi t) hi1 hi2 hi3
  have h2 : ∫ t, t * g t * phi t = -∫ t, g t * -(t * phi t) := by
    rw [← integral_neg]
    congr 1
    ext t
    ring
  rw [h2, h, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stdGaussian_eq_map_prod_orthogonal (e : E) (he : ‖e‖ = 1) :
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

theorem integral_stdGaussian_eq_integral_orthogonal (e : E) (he : ‖e‖ = 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : Integrable f (stdGaussian E)) :
    ∫ x, f x ∂stdGaussian E =
      ∫ w : (ℝ ∙ e)ᗮ, ∫ t, f (t • e + w) ∂gaussianReal 0 1 ∂stdGaussian (ℝ ∙ e)ᗮ := by
  have hm : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 • e + (p.2 : E)) := by fun_prop
  rw [stdGaussian_eq_map_prod_orthogonal e he] at hf ⊢
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable] at hf
  exact integral_prod_symm _ hf

theorem integral_inner_mul_eq_integral_deriv {e : E} (he : ‖e‖ = 1) {F G : E → ℝ}
    (hF : Measurable F) (hG : Measurable G) {M M' : ℝ} (hFb : ∀ y, |F y| ≤ M)
    (hGb : ∀ y, |G y| ≤ M') (hd : ∀ y, HasDerivAt (fun θ : ℝ ↦ F (y + θ • e)) (G y) 0) :
    ∫ y, ⟪e, y⟫ * F y ∂stdGaussian E = ∫ y, G y ∂stdGaussian E := by
  have hint1 : Integrable (fun y ↦ ⟪e, y⟫ * F y) (stdGaussian E) := by
    refine (integrable_inner_stdGaussian e).mul_bdd (c := M) hF.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hFb y
  have hint2 : Integrable G (stdGaussian E) := by
    refine (integrable_const M').mono' hG.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hGb y
  rw [integral_stdGaussian_eq_integral_orthogonal e he hint1,
    integral_stdGaussian_eq_integral_orthogonal e he hint2]
  congr 1
  ext w
  have hw : ⟪e, (w : E)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.mem_span_singleton_self e) w.2
  have hinner : ∀ t : ℝ, ⟪e, t • e + (w : E)⟫ = t := by
    intro t
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, hw]
    ring
  simp_rw [hinner]
  rw [integral_gaussianReal_eq, integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have hd' : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ F (t • e + (w : E))) (G (t • e + (w : E))) t := by
    intro t
    have h := hd (t • e + (w : E))
    have h3 := HasDerivAt.comp_sub_const (f := fun θ : ℝ ↦ F (t • e + (w : E) + θ • e)) t t
      (by rwa [sub_self])
    convert h3 using 1
    ext s
    congr 1
    rw [sub_smul]
    abel
  have h := integral_mul_mul_phi_eq hd' (fun t ↦ hFb _) (fun t ↦ hGb _)
  calc ∫ t, phi t * (t * F (t • e + (w : E))) = ∫ t, t * F (t • e + (w : E)) * phi t := by
        congr 1; ext t; ring
    _ = ∫ t, G (t • e + (w : E)) * phi t := h
    _ = ∫ t, phi t * G (t • e + (w : E)) := by congr 1; ext t; ring

end B0070
