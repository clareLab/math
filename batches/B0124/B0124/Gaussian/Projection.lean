module

public import B0124.Gaussian.Tail
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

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

theorem stdGaussian_inner_preimage (v : E) {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian E {x | ⟪v, x⟫ ∈ s} = gaussianReal 0 1 {t | ‖v‖ * t ∈ s} := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ s) (map_inner_stdGaussian v)
  rwa [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs] at h

theorem stdGaussian_real_inner_gt {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    (stdGaussian E).real {x | b < ⟪u, x⟫} = gaussianTail b := by
  have h := stdGaussian_inner_preimage u (measurableSet_Ioi (a := b))
  simp only [mem_Ioi, hu, one_mul] at h
  rw [measureReal_def, h, show {t : ℝ | b < t} = Ioi b from rfl, ← measureReal_def]
  rfl

theorem stdGaussian_real_inner_le {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    (stdGaussian E).real {x | ⟪u, x⟫ ≤ b} = 1 - gaussianTail b := by
  have h := stdGaussian_inner_preimage u (measurableSet_Iic (a := b))
  simp only [mem_Iic, hu, one_mul] at h
  rw [measureReal_def, h, show {t : ℝ | t ≤ b} = Iic b from rfl, ← measureReal_def,
    gaussianReal_real_Iic]

theorem integrable_inner_stdGaussian (v : E) : Integrable (fun x ↦ ⟪v, x⟫) (stdGaussian E) :=
  (innerSL ℝ v).integrable_comp IsGaussian.integrable_id

theorem integrable_norm_stdGaussian : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
  IsGaussian.integrable_id.norm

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_smul_add_of_mem_orthogonal {e w : E} (hw : w ∈ (ℝ ∙ e)ᗮ) (t : ℝ) :
    ⟪e, t • e + w⟫ = t * ‖e‖ ^ 2 := by
  have : ⟪e, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
  rw [inner_add_right, inner_smul_right, this, real_inner_self_eq_norm_sq]
  ring

end B0124
