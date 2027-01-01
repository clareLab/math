module

public import B0206.Polynomial.TaylorEstimates

@[expose] public section

namespace B0206.Polynomial

open B0206 B0206.Base Finset Filter Topology Metric Set
open scoped ContDiff

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable (h2 : 2 ≤ σ.step)

@[reducible] noncomputable def taylorData : TaylorData σ where
  K := Fintype.card (CoordinateIndex σ (homDim σ) (HorizontalSpace σ))
  trans h s := LinearMap.toContinuousLinearMap ((nodeIsometry σ).toLinearEquiv.toLinearMap ∘ₗ
    (nodeEquiv σ h2).toLinearMap ∘ₗ transfer σ (homDim σ) h s ∘ₗ
      (nodeEquiv σ h2).symm.toLinearMap ∘ₗ (nodeIsometry σ).symm.toLinearEquiv.toLinearMap)
  psi := bump σ h2
  g0 := bumpGradient σ h2
  coefficients ζ τ := nodeIsometry σ (nodeEquiv σ h2 (gradientTaylor σ h2 ζ τ))
  const := LinearMap.toContinuousLinearMap (constantTerm σ (homDim σ) (HorizontalSpace σ) ∘ₗ
    (nodeEquiv σ h2).symm.toLinearMap ∘ₗ (nodeIsometry σ).symm.toLinearEquiv.toLinearMap)
  CT := coefficientBound σ h2
  CR := remainderBound σ h2

theorem taylorData_trans_apply (h : CoordinateSpace 𝔤) (s : ℝ) (x) :
    (taylorData σ h2).trans h s x = nodeIsometry σ (nodeEquiv σ h2 (transfer σ (homDim σ) h s
      ((nodeEquiv σ h2).symm ((nodeIsometry σ).symm x)))) := rfl

theorem taylorData_coefficients (ζ : CoordinateSpace 𝔤) (τ : ℝ) :
    (taylorData σ h2).coefficients ζ τ =
      nodeIsometry σ (nodeEquiv σ h2 (gradientTaylor σ h2 ζ τ)) := rfl

theorem taylorData_trans_coefficients (h : CoordinateSpace 𝔤) (s : ℝ) (ζ : CoordinateSpace 𝔤)
    (τ : ℝ) : (taylorData σ h2).trans h s ((taylorData σ h2).coefficients ζ τ) =
      nodeIsometry σ (nodeEquiv σ h2 (transfer σ (homDim σ) h s (gradientTaylor σ h2 ζ τ))) := by
  rw [taylorData_trans_apply, taylorData_coefficients, LinearIsometryEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem taylorData_norm_trans_le {h : CoordinateSpace 𝔤} (hh : σ.coordinateDist 0 h ≤ 100 / 99)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : ‖(taylorData σ h2).trans h s‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [taylorData_trans_apply, LinearIsometryEquiv.norm_map]
  have hc : 0 < constantScale σ := by linarith [one_le_constantScale σ]
  have h1 := norm_transferMatrix_le (σ := σ) h2 (one_le_transferDefectBound σ h2) hc h
    (transferDefect_le_transferDefectBound σ h2 hh) hs.le hs1 ((nodeIsometry σ).symm x)
  rw [LinearIsometryEquiv.norm_map] at h1
  exact h1

theorem taylorData_trans_comp (h₁ h₂ : CoordinateSpace 𝔤) (s₁ s₂ : ℝ) :
    ((taylorData σ h2).trans h₁ s₁).comp ((taylorData σ h2).trans h₂ s₂) =
      (taylorData σ h2).trans (σ.coordinateMul h₂ (σ.coordinateDilation s₂ h₁)) (s₁ * s₂) := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply, taylorData_trans_apply, taylorData_trans_apply,
    taylorData_trans_apply, LinearIsometryEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    ← transfer_comp σ, LinearMap.comp_apply]

theorem taylorData_trans_zero_one :
    (taylorData σ h2).trans 0 1 = ContinuousLinearMap.id ℝ _ := by
  ext1 x
  rw [taylorData_trans_apply, transfer_zero_one σ h2, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.id_apply]

theorem gradientTaylor_eq_zero {ζ : CoordinateSpace 𝔤} (hζ : 1 ≤ σ.coordinateDist 0 ζ) (τ : ℝ) :
    gradientTaylor σ h2 ζ τ = 0 :=
  scaledTaylor_eq_zero σ h2 (D := homDim σ) (g := bumpGradient σ h2)
    (bumpGradient_eventuallyEq_zero σ h2) hζ τ

theorem taylorData_coefficients_eq_zero {ζ : CoordinateSpace 𝔤} (hζ : 1 ≤ σ.coordinateDist 0 ζ)
    (τ : ℝ) : (taylorData σ h2).coefficients ζ τ = 0 := by
  rw [taylorData_coefficients, gradientTaylor_eq_zero σ h2 hζ τ, LinearEquiv.map_zero,
    LinearIsometryEquiv.map_zero]

theorem taylorData_norm_coefficients_le (ζ : CoordinateSpace 𝔤) :
    ‖(taylorData σ h2).coefficients ζ 1‖ ≤ (taylorData σ h2).CT := by
  rw [taylorData_coefficients, LinearIsometryEquiv.norm_map]
  exact Classical.choose_spec (exists_coefficient_bound σ h2) ζ

include h2 in
theorem one_le_coordinateDist_coordinateMul {ζ h : CoordinateSpace 𝔤}
    (hζ : 3 ≤ σ.coordinateDist 0 ζ) (hh : σ.coordinateDist 0 h ≤ 100 / 99) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    1 ≤ σ.coordinateDist 0 (σ.coordinateMul ζ (σ.coordinateDilation τ h)) := by
  have htri := σ.coordinateDist_triangle h2 0 (σ.coordinateMul ζ (σ.coordinateDilation τ h)) ζ
  have e : σ.coordinateDist (σ.coordinateMul ζ (σ.coordinateDilation τ h)) ζ =
      τ * σ.coordinateDist 0 h := by
    have e0 := σ.coordinateDist_coordinateMul_left h2 ζ (σ.coordinateDilation τ h) 0
    rw [σ.coordinateMul_zero_right h2] at e0
    have e1 := σ.coordinateDist_coordinateDilation h2 hτ 0 h
    rw [map_zero] at e1
    rw [e0, σ.coordinateDist_comm h2, e1]
  have h0 : 0 ≤ σ.coordinateDist 0 h := σ.carnotCaratheodoryDist_nonneg _ _
  rw [e] at htri
  nlinarith

theorem taylorData_coefficients_sub_trans (ζ h : CoordinateSpace 𝔤) (τ : ℝ) :
    (taylorData σ h2).coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) -
      (taylorData σ h2).trans h (1 / 100) ((taylorData σ h2).coefficients ζ τ) =
        nodeIsometry σ (nodeEquiv σ h2 (τ ^ (homDim σ + 1) • nodeRemainder σ h2 (τ, (ζ, h)))) := by
  rw [taylorData_trans_coefficients, taylorData_coefficients, ← map_sub (nodeIsometry σ),
    ← map_sub (nodeEquiv σ h2), show τ / 100 = τ * (1 / 100) by ring]
  congr 2
  rw [gradientTaylor, gradientTaylor, scaledTaylor_coordinateMul_sub_transfer σ
    (contDiff_bumpGradient σ h2) ζ h τ (1 / 100)]
  have hF : ContDiff ℝ ∞ (fun y => remainder σ (bumpGradient σ h2) (homDim σ)
      (τ, (σ.coordinateMul h (σ.coordinateDilation (1 / 100) y), ζ))) := by
    have h3 := (contDiff_nodeRemainder_param σ h2).comp
      ((contDiff_const (c := (τ, (ζ, h)))).prodMk contDiff_id)
    simp only [Function.comp_def] at h3
    exact h3
  rw [← taylor_smul σ hF]
  rfl

theorem taylorData_remainder_vanishes {ζ h : CoordinateSpace 𝔤}
    (hh : σ.coordinateDist 0 h ≤ 100 / 99) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hζ : 3 ≤ σ.coordinateDist 0 ζ) :
    (taylorData σ h2).coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) =
      (taylorData σ h2).trans h (1 / 100) ((taylorData σ h2).coefficients ζ τ) := by
  rw [taylorData_coefficients_eq_zero σ h2
    (one_le_coordinateDist_coordinateMul σ h2 hζ hh hτ hτ1) _,
    taylorData_coefficients_eq_zero σ h2 (by linarith) τ, map_zero]

theorem taylorData_remainder_le {ζ h : CoordinateSpace 𝔤}
    (hh : σ.coordinateDist 0 h ≤ 100 / 99) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ‖(taylorData σ h2).coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) -
      (taylorData σ h2).trans h (1 / 100) ((taylorData σ h2).coefficients ζ τ)‖ ≤
        (taylorData σ h2).CR * τ ^ (homDim σ + 1) := by
  have hCR := Classical.choose_spec (exists_remainder_bound σ h2)
  change _ ≤ remainderBound σ h2 * τ ^ (homDim σ + 1)
  by_cases hζ : σ.coordinateDist 0 ζ ≤ 3
  · rw [taylorData_coefficients_sub_trans, LinearIsometryEquiv.norm_map, LinearEquiv.map_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hCR.2 (τ, (ζ, h)) ⟨⟨hτ.le, hτ1⟩, hζ, hh⟩)
      (by positivity)
  · rw [taylorData_remainder_vanishes σ h2 hh hτ hτ1 (not_le.1 hζ).le, sub_self, norm_zero]
    exact mul_nonneg hCR.1 (by positivity)

theorem taylorData_const_coefficients (ζ : CoordinateSpace 𝔤) (τ : ℝ) :
    (taylorData σ h2).const ((taylorData σ h2).coefficients ζ τ) = (taylorData σ h2).g0 ζ := by
  change constantTerm σ (homDim σ) (HorizontalSpace σ) ((nodeEquiv σ h2).symm
    ((nodeIsometry σ).symm (nodeIsometry σ (nodeEquiv σ h2 (gradientTaylor σ h2 ζ τ))))) =
      bumpGradient σ h2 ζ
  rw [LinearIsometryEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h := scaledTaylor_zero_apply σ (D := homDim σ) (contDiff_bumpGradient σ h2) ζ τ
  rw [σ.coordinateMul_zero_right h2] at h
  exact h

theorem taylorData_norm_const_le (q) : ‖(taylorData σ h2).const q‖ ≤ ‖q‖ := by
  set y := (nodeIsometry σ).symm q with hy
  set S₁ := scaledEquiv σ (homDim σ) (HorizontalSpace σ) (fun _ => 1) (fun _ => one_ne_zero)
    with hS₁
  set L := LinearMap.toContinuousLinearMap (constantTerm σ (homDim σ) (HorizontalSpace σ) ∘ₗ
    S₁.symm.toLinearMap) with hL
  set z := S₁ ((nodeEquiv σ h2).symm y) with hz
  have hc : 0 < constantScale σ := by linarith [one_le_constantScale σ]
  have hconst : (taylorData σ h2).const q = L z := by
    change constantTerm σ (homDim σ) (HorizontalSpace σ) ((nodeEquiv σ h2).symm y) =
      constantTerm σ (homDim σ) (HorizontalSpace σ) (S₁.symm z)
    rw [hz, LinearEquiv.symm_apply_apply]
  have hzle : ‖z‖ ≤ (constantScale σ)⁻¹ * ‖y‖ := by
    refine norm_le_of_abs_le (by positivity) fun i => ?_
    rw [hz, scaledEquiv_apply, one_mul, nodeEquiv, repr_scaledEquiv_symm, abs_div,
      abs_of_pos (nodeWeight_pos σ h2 i), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine inv_anti₀ hc ?_
    change constantScale σ ≤ constantScale σ * transferDefectBound σ h2 ^ (i.1 : ℕ)
    have := one_le_pow₀ (n := (i.1 : ℕ)) (one_le_transferDefectBound σ h2)
    nlinarith
  have hLn : ‖L‖ ≤ constantScale σ := le_max_right _ _
  have hqy : ‖q‖ = ‖y‖ := by rw [hy, LinearIsometryEquiv.norm_map]
  rw [hconst, hqy]
  calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
    _ ≤ constantScale σ * ((constantScale σ)⁻¹ * ‖y‖) :=
        mul_le_mul hLn hzle (norm_nonneg _) hc.le
    _ = ‖y‖ := by field_simp

theorem taylorData_spec : Auxiliary.TaylorEstimates (taylorData σ h2) := by
  refine ⟨fun h s hh hs hs1 => taylorData_norm_trans_le σ h2 hh hs hs1,
    fun h₁ h₂ s₁ s₂ _ _ => taylorData_trans_comp σ h2 h₁ h₂ s₁ s₂,
    taylorData_trans_zero_one σ h2,
    fun ζ τ hζ _ => taylorData_coefficients_eq_zero σ h2 hζ τ,
    taylorData_norm_coefficients_le σ h2,
    fun ζ h τ hh hτ hτ1 => ⟨taylorData_remainder_le σ h2 hh hτ hτ1,
      taylorData_remainder_vanishes σ h2 hh hτ hτ1⟩,
    fun ζ τ _ => taylorData_const_coefficients σ h2 ζ τ,
    taylorData_norm_const_le σ h2,
    contDiff_bump σ h2, bump_zero σ h2,
    fun x hx => bump_eventuallyEq_zero_of_le σ h2 hx,
    (contDiff_bumpGradient σ h2).continuous,
    hasCompactSupport_horizontalGradient σ h2 _,
    fun x i => hasDerivAt_bump_line σ h2 _ x i⟩

end B0206.Polynomial
