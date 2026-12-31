module

public import B0197.Kernel.AuxiliaryField

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def comparisonKernel (hk : 0 < k) (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k) :
    ℝ :=
  ∑ j ∈ J, (inner ℝ (auxiliaryVector hk j x e) (auxiliaryVector hk j y e') -
    inner ℝ (layerVector j x e) (layerVector j y e'))

def comparisonForm (hk : 0 < k) (J : Finset ℤ) (x y : Heis k) :
    HorizontalSpace k →ₗ[ℝ] HorizontalSpace k →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (comparisonKernel hk J x y)
    (fun e₁ e₂ e' => by
      simp only [comparisonKernel, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [auxiliaryVector_add, layerVector_add hk, inner_add_left, inner_add_left]
      ring)
    (fun c e e' => by
      simp only [comparisonKernel, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [auxiliaryVector_smul, layerVector_smul hk, real_inner_smul_left, real_inner_smul_left]
      ring)
    (fun e e₁ e₂ => by
      simp only [comparisonKernel, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [auxiliaryVector_add, layerVector_add hk, inner_add_right, inner_add_right]
      ring)
    (fun c e e' => by
      simp only [comparisonKernel, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [auxiliaryVector_smul, layerVector_smul hk, real_inner_smul_right,
        real_inner_smul_right]
      ring)

theorem comparisonForm_apply (hk : 0 < k) (J : Finset ℤ) (x y : Heis k)
    (e e' : HorizontalSpace k) : comparisonForm hk J x y e e' = comparisonKernel hk J x y e e' :=
  rfl

theorem bilinear_eq_sum (β : HorizontalSpace k →ₗ[ℝ] HorizontalSpace k →ₗ[ℝ] ℝ)
    (e e' : HorizontalSpace k) :
    β e e' = ∑ s, ∑ s', inner ℝ (EuclideanSpace.single s (1 : ℝ)) e *
      inner ℝ (EuclideanSpace.single s' (1 : ℝ)) e' *
        β (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1) := by
  conv_lhs => rw [OperatorField.eq_sum_inner_single e, OperatorField.eq_sum_inner_single e']
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem abs_bilinear_le (β : HorizontalSpace k →ₗ[ℝ] HorizontalSpace k →ₗ[ℝ] ℝ)
    (e e' : HorizontalSpace k) :
    |β e e'| ≤ (∑ s, ∑ s', |β (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1)|) *
      ‖e‖ * ‖e'‖ := by
  have hc : ∀ (s : Fin k ⊕ Fin k) (u : HorizontalSpace k),
      |inner ℝ (EuclideanSpace.single s (1 : ℝ)) u| ≤ ‖u‖ := fun s u =>
    (abs_real_inner_le_norm _ _).trans (by rw [EuclideanSpace.orthonormal_single.1 s, one_mul])
  rw [bilinear_eq_sum]
  calc |∑ s, ∑ s', inner ℝ (EuclideanSpace.single s (1 : ℝ)) e *
        inner ℝ (EuclideanSpace.single s' (1 : ℝ)) e' *
          β (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1)| ≤
        ∑ s, ∑ s', |inner ℝ (EuclideanSpace.single s (1 : ℝ)) e *
          inner ℝ (EuclideanSpace.single s' (1 : ℝ)) e' *
            β (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s, ∑ s', ‖e‖ * ‖e'‖ *
          |β (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1)| :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hc s e) (hc s' e') (abs_nonneg _)
            (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        ring

def basisEntry (k : ℕ) (s s' : Fin k ⊕ Fin k) (u : Heis k) : ℝ :=
  auxiliaryKernel k u * inner ℝ (layerVector 0 1 (EuclideanSpace.single s (1 : ℝ)))
    (layerVector 0 1 (EuclideanSpace.single s' (1 : ℝ))) -
  derivKernel u ((horizontalEquiv k).symm (EuclideanSpace.single s 1))
    ((horizontalEquiv k).symm (EuclideanSpace.single s' 1))

theorem comparisonKernel_single (hk : 0 < k) (J : Finset ℤ) (x y : Heis k)
    (s s' : Fin k ⊕ Fin k) :
    comparisonKernel hk J x y (EuclideanSpace.single s 1) (EuclideanSpace.single s' 1) =
      ∑ j ∈ J, basisEntry k s s' (dilation (scale j)⁻¹ (x⁻¹ * y)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_auxiliaryVector, inner_layerVector j x y, basisEntry]

theorem basisEntry_one (hk : 0 < k) (s s' : Fin k ⊕ Fin k) : basisEntry k s s' 1 = 0 := by
  rw [basisEntry, auxiliaryKernel_one hk, one_mul, inner_layerVector, inv_mul_cancel,
    dilation_one, sub_self]

theorem exists_basisEntry_lipschitz (hk : 0 < k) (s s' : Fin k ⊕ Fin k) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ u u' : Heis k, |basisEntry k s s' u' - basisEntry k s s' u| ≤ L * heisDist u u' := by
  obtain ⟨A, hA0, hA⟩ := exists_auxiliaryKernel_lipschitz hk
  obtain ⟨B, hB0, hB⟩ := exists_derivKernel_lipschitz hk
    ((horizontalEquiv k).symm (EuclideanSpace.single s 1))
    ((horizontalEquiv k).symm (EuclideanSpace.single s' 1))
  set G := inner ℝ (layerVector 0 1 (EuclideanSpace.single s (1 : ℝ)))
    (layerVector 0 1 (EuclideanSpace.single s' (1 : ℝ)))
  refine ⟨A * |G| + B, by positivity, fun u u' => ?_⟩
  have e : basisEntry k s s' u' - basisEntry k s s' u =
      (auxiliaryKernel k u' - auxiliaryKernel k u) * G -
        (derivKernel u' ((horizontalEquiv k).symm (EuclideanSpace.single s 1))
          ((horizontalEquiv k).symm (EuclideanSpace.single s' 1)) -
        derivKernel u ((horizontalEquiv k).symm (EuclideanSpace.single s 1))
          ((horizontalEquiv k).symm (EuclideanSpace.single s' 1))) := by
    simp only [basisEntry, G]
    ring
  rw [e]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  rw [abs_mul]
  have h1 := mul_le_mul_of_nonneg_right (hA u u') (abs_nonneg G)
  have h2 := hB u u'
  nlinarith [heisDist_nonneg u u']

theorem basisEntry_eq_zero (hk : 0 < k) (s s' : Fin k ⊕ Fin k) {u : Heis k}
    (hu : 1 / 4 ≤ heisDist 1 u) : basisEntry k s s' u = 0 := by
  rw [basisEntry, auxiliaryKernel_eq_zero hk hu, zero_mul, derivKernel_eq_zero hk hu, sub_zero]

theorem exists_comparison_bound (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖ := by
  choose L hL0 hL using exists_basisEntry_lipschitz hk
  refine ⟨∑ s, ∑ s', L s s' / 2, Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
    div_nonneg (hL0 s s') zero_le_two, fun J x y e e' => ?_⟩
  rw [← comparisonForm_apply]
  refine (abs_bilinear_le _ e e').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_) (norm_nonneg _))
    (norm_nonneg _))
  rw [comparisonForm_apply, comparisonKernel_single]
  exact abs_sum_dyadic_le hk (hL0 s s') (basisEntry_one hk s s') (hL s s')
    (fun u hu => basisEntry_eq_zero hk s s' hu) J x y

theorem exists_comparison_shell_bound (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : Finset ℤ) (x y y' : Heis k) (r : ℝ), 0 < r → r ≤ heisDist x y → r ≤ heisDist x y' →
      ∀ e e' : HorizontalSpace k, |comparisonKernel hk J x y e e' -
        comparisonKernel hk J x y' e e'| ≤ C * ‖e‖ * ‖e'‖ * (heisDist y y' / r) := by
  choose L hL0 hL using exists_basisEntry_lipschitz hk
  refine ⟨∑ s, ∑ s', L s s' / 2, Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
    div_nonneg (hL0 s s') zero_le_two, fun J x y y' r hr hy hy' e e' => ?_⟩
  have hd : 0 ≤ heisDist y y' / r := div_nonneg (heisDist_nonneg y y') hr.le
  have h := abs_bilinear_le (comparisonForm hk J x y - comparisonForm hk J x y') e e'
  simp only [LinearMap.sub_apply, comparisonForm_apply] at h
  refine h.trans ?_
  have hb : ∀ s s', |comparisonKernel hk J x y (EuclideanSpace.single s 1)
      (EuclideanSpace.single s' 1) - comparisonKernel hk J x y' (EuclideanSpace.single s 1)
        (EuclideanSpace.single s' 1)| ≤ L s s' / 2 * (heisDist y y' / r) := fun s s' => by
    rw [comparisonKernel_single, comparisonKernel_single]
    refine (abs_sum_dyadic_sub_le hk (hL0 s s') (hL s s')
      (fun u hu => basisEntry_eq_zero hk s s' hu) J hr hy hy').trans (le_of_eq ?_)
    field_simp
  calc (∑ s, ∑ s', |comparisonKernel hk J x y (EuclideanSpace.single s 1)
        (EuclideanSpace.single s' 1) - comparisonKernel hk J x y' (EuclideanSpace.single s 1)
          (EuclideanSpace.single s' 1)|) * ‖e‖ * ‖e'‖ ≤
        (∑ s, ∑ s', L s s' / 2 * (heisDist y y' / r)) * ‖e‖ * ‖e'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => hb s s') (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by
        simp only [← Finset.sum_mul]
        ring

theorem abs_apply_le_of_representation {Λ : StrongDual ℝ (HorizontalFields k)}
    {σ : Heis k → HorizontalSpace k} {m : Measure (Heis k)} [IsFiniteMeasure m]
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m)
    (hσ : ∀ x, ‖σ x‖ ≤ 1) {G : HorizontalFields k} {C : ℝ} (hG : ∀ y, ‖G y‖ ≤ C) :
    |Λ G| ≤ C * m.real Set.univ := by
  rw [hrep, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
  calc ‖inner ℝ (σ y) (G y)‖ ≤ ‖σ y‖ * ‖G y‖ := norm_inner_le_norm _ _
    _ ≤ 1 * C := mul_le_mul (hσ y) (hG y) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

theorem norm_le_of_abs_inner_le {u : HorizontalSpace k} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ e, |inner ℝ u e| ≤ C * ‖e‖) : ‖u‖ ≤ C := by
  have h1 := h u
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]
    exact hC
  · exact le_of_mul_le_mul_right (by nlinarith) hu

theorem sum_apply_fields (J : Finset ℤ) (f : ℤ → HorizontalFields k) (x : Heis k) :
    (∑ j ∈ J, f j) x = ∑ j ∈ J, f j x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem abs_auxiliaryEnergy_sub_layerEnergy_le (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : Finset ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) (σ : Heis k → HorizontalSpace k)
      (m : Measure (Heis k)), IsFiniteMeasure m →
      (∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m) → (∀ x, ‖σ x‖ ≤ 1) →
        |auxiliaryEnergy hk J Λ - layerEnergy hk J Λ| ≤ C * m.real Set.univ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_comparison_bound hk
  refine ⟨C, hC0, fun J Λ σ m hm hrep hσ => ?_⟩
  have hM : 0 ≤ m.real Set.univ := measureReal_nonneg
  set G : ℤ → HorizontalFields k := fun j =>
    (auxiliaryField hk j).synthesis hk (auxiliaryTransform hk j Λ)
  set H : ℤ → HorizontalFields k := fun j => layerField hk j (layerTransform hk j Λ)
  have hG : ∀ j, ‖auxiliaryTransform hk j Λ‖ ^ 2 = Λ (G j) := fun j => by
    rw [← real_inner_self_eq_norm_sq]
    exact OperatorField.inner_transform hk _ Λ _
  have hH : ∀ j, ‖layerTransform hk j Λ‖ ^ 2 = Λ (H j) := fun j => by
    rw [← real_inner_self_eq_norm_sq, inner_layerTransform]
  have e1 : auxiliaryEnergy hk J Λ - layerEnergy hk J Λ = Λ (∑ j ∈ J, (G j - H j)) := by
    rw [auxiliaryEnergy, layerEnergy, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG, hH, map_sub]
  have hF : ∀ x, ‖(∑ j ∈ J, (G j - H j)) x‖ ≤ C * m.real Set.univ := fun x => by
    refine norm_le_of_abs_inner_le (by positivity) fun e => ?_
    set Φ : HorizontalFields k := ∑ j ∈ J, ((auxiliaryField hk j).synthesis hk
      (auxiliaryVector hk j x e) - layerField hk j (layerVector j x e)) with hΦdef
    have e2 : inner ℝ ((∑ j ∈ J, (G j - H j)) x) e = Λ Φ := by
      rw [hΦdef, sum_apply_fields, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show inner ℝ (G j x - H j x) e = _
      rw [inner_sub_left, map_sub]
      congr 1
      · show inner ℝ ((ContinuousLinearMap.adjoint (auxiliaryOperator hk j x))
          (auxiliaryTransform hk j Λ)) e = _
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact OperatorField.inner_transform hk _ Λ _
      · show inner ℝ (layerField hk j (layerTransform hk j Λ) x) e = _
        rw [inner_layerField hk, real_inner_comm, inner_layerTransform]
    have hΦ : ∀ y, ‖Φ y‖ ≤ C * ‖e‖ := fun y => by
      refine norm_le_of_abs_inner_le (by positivity) fun e' => ?_
      have e3 : inner ℝ (Φ y) e' = comparisonKernel hk J y x e' e := by
        rw [hΦdef, sum_apply_fields, sum_inner, comparisonKernel]
        refine Finset.sum_congr rfl fun j _ => ?_
        show inner ℝ ((ContinuousLinearMap.adjoint (auxiliaryOperator hk j y))
          (auxiliaryVector hk j x e) - layerField hk j (layerVector j x e) y) e' = _
        rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_layerField hk,
          auxiliaryOperator_apply, real_inner_comm (auxiliaryVector hk j y e')]
      rw [e3]
      refine (hC J y x e' e).trans (le_of_eq ?_)
      ring
    rw [e2]
    refine (abs_apply_le_of_representation hrep hσ hΦ).trans (le_of_eq ?_)
    ring
  rw [e1]
  refine (abs_apply_le_of_representation hrep hσ hF).trans (le_of_eq ?_)
  ring

end

end B0197
