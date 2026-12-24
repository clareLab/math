module

public import B0049.Cone.FirstOrder
public import B0049.Cone.Positivity
public import B0049.Gaussian.Stretch
public import B0049.Comparison.NotMem

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem convex_polyCone {N : ℕ} (u : Fin N → E) : Convex ℝ (polyCone u) := by
  intro x hx y hy s t hs ht _
  simp only [polyCone, mem_ofPred_eq] at hx hy ⊢
  intro j
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_nonneg hs (hx j), mul_nonneg ht (hy j)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_mem_polyCone {N : ℕ} {u : Fin N → E} {x : E} (hx : x ∈ polyCone u) {t : ℝ}
    (ht : 0 ≤ t) : t • x ∈ polyCone u := by
  simp only [polyCone, mem_ofPred_eq] at hx ⊢
  intro j
  rw [real_inner_smul_right]
  exact mul_nonneg ht (hx j)

theorem normalCone_bound {n : E} {N : ℕ} [NeZero N] (a : Fin N → (ℝ ∙ n)ᗮ) (j : Fin N) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hh : ∀ x, 0 ≤ supportFun a x)
    (hnull : stdGaussian (ℝ ∙ n)ᗮ {x | supportFun a x = 0} = 0)
    (hfoc : ∀ w : (ℝ ∙ n)ᗮ, ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0) :
    ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
        ∂stdGaussian (ℝ ∙ n)ᗮ ≤
      (∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ) *
        ∫ z, mills (√(1 - m ^ 2) * |z|) ∂gaussianReal 0 1 := by
  have hAc : IsClosed (normalCone a (a j)) := isClosed_normalCone a (a j)
  have hAm : MeasurableSet (normalCone a (a j)) := hAc.measurableSet
  have hhc : Continuous (supportFun a) := continuous_supportFun a
  have hκ := sqrt_pi_div_two_pos
  have hr : 0 < √(1 - m ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hr1 : √(1 - m ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hc0 : 0 < √(π / 2) * √(1 - m ^ 2) := mul_pos hκ hr
  have hc1 : √(π / 2) * √(1 - m ^ 2) < √(π / 2) := by nlinarith
  have hcκ : √(π / 2) * √(1 - m ^ 2) / √(π / 2) = √(1 - m ^ 2) :=
    mul_div_cancel_left₀ _ hκ.ne'
  have hφint : Integrable (fun x ↦ phi (supportFun a x)) (stdGaussian (ℝ ∙ n)ᗮ) :=
    Integrable.of_bound (continuous_phi.comp hhc).aestronglyMeasurable (phi 0)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (phi_nonneg _)]
        exact phi_le _)
  have hmint : Integrable (fun x ↦ phi (supportFun a x) * mills (supportFun a x))
      (stdGaussian (ℝ ∙ n)ᗮ) := by
    refine Integrable.of_bound ((continuous_phi.comp hhc).measurable.mul
      (antitone_mills.measurable.comp hhc.measurable)).aestronglyMeasurable
      (phi 0 * √(π / 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _) (mills_pos _).le)]
    exact mul_le_mul (phi_le _) (mills_le (hh x)) (mills_pos _).le (phi_nonneg 0)
  have hZ0 : 0 ≤ ∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ :=
    setIntegral_nonneg hAm fun x _ ↦ phi_nonneg _
  rcases hZ0.eq_or_lt with hZ | hZpos
  · rw [← hZ, zero_mul]
    calc ∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
          ∂stdGaussian (ℝ ∙ n)ᗮ
        ≤ ∫ x in normalCone a (a j), phi (supportFun a x) * √(π / 2) ∂stdGaussian (ℝ ∙ n)ᗮ :=
          setIntegral_mono_on hmint.integrableOn (hφint.mul_const _).integrableOn hAm
            fun x _ ↦ mul_le_mul_of_nonneg_left (mills_le (hh x)) (phi_nonneg _)
      _ = (∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ) * √(π / 2) :=
          integral_mul_const _ _
      _ = 0 := by rw [← hZ, zero_mul]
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
  set v := (√(1 + ‖α‖ ^ 2))⁻¹ • α with hvdef
  set F := stretchEquiv α '' normalCone a (a j) with hFdef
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
  have hfc := mills_comparison hFc hFconv hFcone hc0 hc1 hFpos hFb hFb' hFfoc
  rw [hFd, hFa, hcκ] at hfc
  have h2 : √(1 + ‖α‖ ^ 2) * √(2 * π) *
      (∫ x in normalCone a (a j), phi (supportFun a x) * mills (supportFun a x)
        ∂stdGaussian (ℝ ∙ n)ᗮ) ≤
      √(1 + ‖α‖ ^ 2) * √(2 * π) *
        ((∫ x in normalCone a (a j), phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ) *
          ∫ z, mills (√(1 - m ^ 2) * |z|) ∂gaussianReal 0 1) := by
    rw [← mul_assoc]
    exact hfc
  exact le_of_mul_le_mul_left h2 (mul_pos hσ hS2)

end B0049
