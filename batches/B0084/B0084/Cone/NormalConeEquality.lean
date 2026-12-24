module

public import B0084.Comparison.EqualityCase
public import B0084.Cone.StretchImage

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem eq_zero_of_normalCone_eq {n : E} {N : ℕ} [NeZero N] (a : Fin N → (ℝ ∙ n)ᗮ) (j : Fin N)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hh : ∀ x, 0 ≤ supportFun a x)
    (hnull : stdGaussian (ℝ ∙ n)ᗮ {x | supportFun a x = 0} = 0)
    (hfoc : ∀ w : (ℝ ∙ n)ᗮ, ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0)
    (hZpos : 0 < ∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ)
    (heq : ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
        ∂stdGaussian (ℝ ∙ n)ᗮ =
      (∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ) *
        ∫ z, mills (√(1 - m ^ 2) * |z|) ∂gaussianReal 0 1) :
    a j ≠ 0 ∧ ∀ r : (ℝ ∙ n)ᗮ, ⟪r, a j⟫ = 0 →
      (∀ x ∈ normalCone a (a j), ⟪a j, x⟫ = 0 → ⟪r, x⟫ = 0) → r = 0 := by
  have hκ := sqrt_pi_div_two_pos
  have hr : 0 < √(1 - m ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hr1 : √(1 - m ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hc1 : √(π / 2) * √(1 - m ^ 2) < √(π / 2) := by nlinarith
  have hcκ : √(π / 2) * √(1 - m ^ 2) / √(π / 2) = √(1 - m ^ 2) :=
    mul_div_cancel_left₀ _ hκ.ne'
  have hσ : 0 < √(1 + ‖a j‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hhA : ∀ x ∈ normalCone a (a j), supportFun a x = ⟪a j, x⟫ :=
    fun x hx ↦ supportFun_eq_of_mem_normalCone ⟨j, rfl⟩ hx
  have hv : ∀ x, ⟪(√(1 + ‖a j‖ ^ 2))⁻¹ • a j, stretchMap (a j) x⟫ = ⟪a j, x⟫ := fun x ↦ by
    rw [real_inner_smul_left, inner_stretchMap_self, inv_mul_cancel_left₀ hσ.ne']
  have hα0 : a j ≠ 0 := by
    intro h0
    have hA0 : stdGaussian (ℝ ∙ n)ᗮ (normalCone a (a j)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      show supportFun a x = 0
      rw [hhA x hx, h0, inner_zero_left]
    rw [setIntegral_measure_zero _ hA0] at hZpos
    exact lt_irrefl _ hZpos
  refine ⟨hα0, fun r hrα hrx ↦ ?_⟩
  obtain ⟨hFc, hFconv, hFcone, hFpos, hFb, hFb', hFfoc, hFa, hFd⟩ :=
    stretchEquiv_image_normalCone a j hh hnull hfoc hZpos rfl rfl
  refine eq_zero_of_setIntegral_mills_eq hFc hFconv hFcone (mul_pos hκ hr) hc1 hFpos hFb hFb'
    hFfoc (by rw [hFd, hFa, hcκ, heq]; ring) ?_ ?_
  · rw [real_inner_smul_right, hrα, mul_zero]
  · rintro _ ⟨x, hx, rfl⟩ hy
    rw [stretchEquiv_apply, hv] at hy
    rw [stretchEquiv_apply, stretchMap_apply, hy, mul_zero, zero_smul, add_zero]
    exact hrx x hx hy

end B0084
