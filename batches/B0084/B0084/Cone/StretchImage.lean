module

public import B0049.Cone.NormalCones

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem stretchEquiv_image_normalCone {n : E} {N : ℕ} [NeZero N] (a : Fin N → (ℝ ∙ n)ᗮ)
    (j : Fin N) {m : ℝ} (hh : ∀ x, 0 ≤ supportFun a x)
    (hnull : stdGaussian (ℝ ∙ n)ᗮ {x | supportFun a x = 0} = 0)
    (hfoc : ∀ w : (ℝ ∙ n)ᗮ, ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0)
    (hZpos : 0 < ∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ)
    {F : Set (ℝ ∙ n)ᗮ} (hFdef : F = stretchEquiv (a j) '' normalCone a (a j))
    {v : (ℝ ∙ n)ᗮ} (hvdef : v = (√(1 + ‖a j‖ ^ 2))⁻¹ • a j) :
    IsClosed F ∧ Convex ℝ F ∧ (∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) ∧
      0 < stdGaussian (ℝ ∙ n)ᗮ F ∧ (∀ y ∈ F, 0 ≤ ⟪v, y⟫) ∧
      stdGaussian (ℝ ∙ n)ᗮ {y ∈ F | ⟪v, y⟫ = 0} = 0 ∧
      (∀ z : (ℝ ∙ n)ᗮ, ∫ y in F, (⟪v, y⟫ - √(π / 2) * √(1 - m ^ 2)) * ⟪z, y⟫
        ∂stdGaussian (ℝ ∙ n)ᗮ = 0) ∧
      (stdGaussian (ℝ ∙ n)ᗮ F).toReal = √(1 + ‖a j‖ ^ 2) * √(2 * π) *
        ∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ ∧
      ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = √(1 + ‖a j‖ ^ 2) * √(2 * π) *
        ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
          ∂stdGaussian (ℝ ∙ n)ᗮ := by
  subst hFdef hvdef
  have hAc : IsClosed (normalCone a (a j)) := isClosed_normalCone a (a j)
  have hAm : MeasurableSet (normalCone a (a j)) := hAc.measurableSet
  set α := a j with hαdef
  have hσ : 0 < √(1 + ‖α‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hhA : ∀ x ∈ normalCone a (a j), supportFun a x = ⟪α, x⟫ :=
    fun x hx ↦ supportFun_eq_of_mem_normalCone ⟨j, rfl⟩ hx
  have hexp : ∀ x, exp (-⟪α, x⟫ ^ 2 / 2) = √(2 * π) * phi ⟪α, x⟫ := fun x ↦ by
    rw [phi, mul_inv_cancel_left₀ hS2.ne']
  have htr : ∀ {B : Set (ℝ ∙ n)ᗮ}, IsClosed B → B ⊆ normalCone a (a j) →
      ∀ {G : (ℝ ∙ n)ᗮ → ℝ}, Measurable G →
      ∫ y in stretchEquiv α '' B, G y ∂stdGaussian (ℝ ∙ n)ᗮ =
        √(1 + ‖α‖ ^ 2) * √(2 * π) *
          ∫ x in B, phi (supportFun a x) * G (stretchMap α x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    intro B hB hBA G hG
    rw [setIntegral_image_stretchEquiv α hB hG, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hB.measurableSet fun x hx ↦ ?_
    simp only [hexp, hhA x (hBA hx)]
    ring
  have hv : ∀ x, ⟪(√(1 + ‖α‖ ^ 2))⁻¹ • α, stretchMap α x⟫ = ⟪α, x⟫ := fun x ↦ by
    rw [real_inner_smul_left, inner_stretchMap_self, inv_mul_cancel_left₀ hσ.ne']
  set v := (√(1 + ‖α‖ ^ 2))⁻¹ • α
  set F := stretchEquiv α '' normalCone a (a j)
  have hFa : (stdGaussian (ℝ ∙ n)ᗮ F).toReal = √(1 + ‖α‖ ^ 2) * √(2 * π) *
      ∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    have h1 := htr hAc subset_rfl (G := fun _ ↦ (1 : ℝ)) measurable_const
    simp only [mul_one] at h1
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    exact h1
  have hFpos : 0 < stdGaussian (ℝ ∙ n)ᗮ F := by
    have h1 : 0 < (stdGaussian (ℝ ∙ n)ᗮ F).toReal := by
      rw [hFa]
      exact mul_pos (mul_pos hσ hS2) hZpos
    exact (ENNReal.toReal_pos_iff.1 h1).1
  have hFc : IsClosed F := (stretchEquiv α).toHomeomorph.isClosed_image.2 hAc
  have hFconv : Convex ℝ F := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ s t hs ht hst
    exact ⟨s • x₁ + t • x₂, convex_normalCone a (a j) hx₁ hx₂ hs ht hst,
      by rw [map_add, map_smul, map_smul]⟩
  have hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F := by
    rintro _ ⟨x, hx, rfl⟩ t ht
    exact ⟨t • x, smul_mem_normalCone hx ht, by rw [map_smul]⟩
  have hFb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [stretchEquiv_apply, hv, ← hhA x hx]
    exact hh x
  have hFb' : stdGaussian (ℝ ∙ n)ᗮ {y ∈ F | ⟪v, y⟫ = 0} = 0 := by
    set B := normalCone a (a j) ∩ {x | ⟪α, x⟫ = 0} with hBdef
    have hBc : IsClosed B :=
      hAc.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    have hset : {y ∈ F | ⟪v, y⟫ = 0} = stretchEquiv α '' B := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [stretchEquiv_apply, hv] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [stretchEquiv_apply, hv]
        exact hy
    have hBnull : stdGaussian (ℝ ∙ n)ᗮ B = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      show supportFun a x = 0
      rw [hhA x hx.1]
      exact hx.2
    have h1 := htr hBc inter_subset_left (G := fun _ ↦ (1 : ℝ)) measurable_const
    simp only [mul_one] at h1
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      setIntegral_measure_zero _ hBnull, mul_zero] at h1
    rw [hset]
    exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right (measure_ne_top _ _)
  have hFfoc : ∀ z : (ℝ ∙ n)ᗮ, ∫ y in F, (⟪v, y⟫ - √(π / 2) * √(1 - m ^ 2)) * ⟪z, y⟫
      ∂stdGaussian (ℝ ∙ n)ᗮ = 0 := by
    intro z
    rw [htr hAc subset_rfl (G := fun y ↦ (⟪v, y⟫ - √(π / 2) * √(1 - m ^ 2)) * ⟪z, y⟫)
      (((continuous_const.inner continuous_id).sub continuous_const).mul
        (continuous_const.inner continuous_id)).measurable]
    have h1 : ∫ x in normalCone a (a j), phi (supportFun a x) *
        ((⟪v, stretchMap α x⟫ - √(π / 2) * √(1 - m ^ 2)) * ⟪z, stretchMap α x⟫)
          ∂stdGaussian (ℝ ∙ n)ᗮ =
        ∫ x in normalCone a (a j), phi (supportFun a x) *
          (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪stretchMap α z, x⟫
            ∂stdGaussian (ℝ ∙ n)ᗮ := by
      refine setIntegral_congr_fun hAm fun x hx ↦ ?_
      rw [hv, ← hhA x hx, ← inner_stretchMap]
      ring
    rw [h1, hfoc (stretchMap α z), mul_zero]
  have hFd : ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = √(1 + ‖α‖ ^ 2) * √(2 * π) *
      ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
        ∂stdGaussian (ℝ ∙ n)ᗮ := by
    rw [htr hAc subset_rfl (G := fun y ↦ mills ⟪v, y⟫)
      (antitone_mills.measurable.comp (continuous_const.inner continuous_id).measurable)]
    congr 1
    refine setIntegral_congr_fun hAm fun x hx ↦ ?_
    rw [hv, ← hhA x hx]
  exact ⟨hFc, hFconv, hFcone, hFpos, hFb, hFb', hFfoc, hFa, hFd⟩

end B0084
