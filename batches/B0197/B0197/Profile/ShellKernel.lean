module

public import B0197.Profile.UniformBound
public import B0197.Product.LayerBounds
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem comparisonKernel_symm (hk : 0 < k) (J : Finset ℤ) (x y : Heis k)
    (e e' : HorizontalSpace k) :
    comparisonKernel hk J y x e' e = comparisonKernel hk J x y e e' := by
  simp only [comparisonKernel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (auxiliaryVector hk j x e) (auxiliaryVector hk j y e'),
    real_inner_comm (layerVector j x e) (layerVector j y e')]

theorem continuous_basisEntry (hk : 0 < k) [Fact (0 < k)] (s s' : Fin k ⊕ Fin k) :
    Continuous (basisEntry k s s') := by
  obtain ⟨L, -, hL⟩ := exists_basisEntry_lipschitz hk s s'
  refine (LipschitzWith.of_dist_le' (K := L) fun u u' => ?_).continuous
  rw [Real.dist_eq, dist_eq_heisDist, abs_sub_comm]
  exact hL u u'

theorem comparisonKernel_eq_sum (hk : 0 < k) (J : Finset ℤ) (x y : Heis k)
    (e e' : HorizontalSpace k) :
    comparisonKernel hk J x y e e' = ∑ s, ∑ s', inner ℝ (EuclideanSpace.single s (1 : ℝ)) e *
      inner ℝ (EuclideanSpace.single s' (1 : ℝ)) e' *
        ∑ j ∈ J, basisEntry k s s' (dilation (scale j)⁻¹ (x⁻¹ * y)) := by
  rw [← comparisonForm_apply, bilinear_eq_sum]
  simp only [comparisonForm_apply, comparisonKernel_single]

theorem continuous_comparisonKernel (hk : 0 < k) [Fact (0 < k)] (J : Finset ℤ)
    (e e' : HorizontalSpace k) :
    Continuous fun p : Heis k × Heis k => comparisonKernel hk J p.1 p.2 e e' := by
  simp_rw [comparisonKernel_eq_sum]
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun s' _ =>
    continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_basisEntry hk s s').comp
      ((continuous_dilation _).comp (continuous_mul_heis.comp
        ((continuous_inv_heis.comp continuous_fst).prodMk continuous_snd))))

theorem stronglyMeasurable_comparisonKernel (hk : 0 < k) [Fact (0 < k)] (J : Finset ℤ)
    {α : Type*} [MeasurableSpace α] {a b : α → Heis k} {u v : α → HorizontalSpace k}
    (ha : Measurable a) (hb : Measurable b) (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) :
    StronglyMeasurable fun t => comparisonKernel hk J (a t) (b t) (u t) (v t) := by
  have h : ∀ t, comparisonKernel hk J (a t) (b t) (u t) (v t) =
      ∑ s, ∑ s', inner ℝ (EuclideanSpace.single s (1 : ℝ)) (u t) *
        inner ℝ (EuclideanSpace.single s' (1 : ℝ)) (v t) *
          comparisonKernel hk J (a t) (b t) (EuclideanSpace.single s 1)
            (EuclideanSpace.single s' 1) := fun t => by
    rw [← comparisonForm_apply, bilinear_eq_sum]
    rfl
  simp_rw [h]
  refine Finset.stronglyMeasurable_fun_sum _ fun s _ =>
    Finset.stronglyMeasurable_fun_sum _ fun s' _ => ?_
  refine (StronglyMeasurable.mul ?_ ?_).mul ?_
  · exact (continuous_const.inner continuous_id).comp_stronglyMeasurable hu
  · exact (continuous_const.inner continuous_id).comp_stronglyMeasurable hv
  · exact ((continuous_comparisonKernel hk J _ _).measurable.comp
      (ha.prodMk hb)).stronglyMeasurable

theorem comparisonKernel_eq_zero_of_le (hk : 0 < k) {J : Finset ℤ} {x y : Heis k}
    (h : ∀ j ∈ J, scale j ≤ 4 * heisDist x y) (e e' : HorizontalSpace k) :
    comparisonKernel hk J x y e e' = 0 := by
  rw [comparisonKernel_eq_sum]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_
  have h0 : ∀ j ∈ J, basisEntry k s s' (dilation (scale j)⁻¹ (x⁻¹ * y)) = 0 := fun j hj => by
    refine basisEntry_eq_zero hk s s' ?_
    have hs := scale_pos j
    have h1 := h j hj
    rw [heisDist_one_dilation hk hs, inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  rw [Finset.sum_eq_zero h0, mul_zero]

theorem exists_comparisonKernel_le_dist (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤
        C * (heisDist x y * ∑ j ∈ J, (scale j)⁻¹) * ‖e‖ * ‖e'‖ := by
  choose L hL0 hL using exists_basisEntry_lipschitz hk
  refine ⟨∑ s, ∑ s', L s s', Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => hL0 s s',
    fun J x y e e' => ?_⟩
  rw [← comparisonForm_apply]
  refine (abs_bilinear_le _ e e').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ?_ (norm_nonneg _)) (norm_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s' _ => ?_
  rw [comparisonForm_apply, comparisonKernel_single, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := hL s s' 1 (dilation (scale j)⁻¹ (x⁻¹ * y))
  rw [basisEntry_one hk, sub_zero, heisDist_one_dilation hk (scale_pos j)] at h1
  refine h1.trans (le_of_eq ?_)
  ring

theorem abs_comparisonKernel_le_of_norm_le_one (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (J : Finset ℤ) (x y : Heis k)
    {e e' : HorizontalSpace k} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1) :
    |comparisonKernel hk J x y e e'| ≤ C := by
  refine (hC J x y e e').trans ?_
  have h1 : ‖e‖ * ‖e'‖ ≤ 1 := by nlinarith [norm_nonneg e, norm_nonneg e']
  calc C * ‖e‖ * ‖e'‖ = C * (‖e‖ * ‖e'‖) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC0
    _ = C := mul_one C

theorem integrable_mul_comparisonKernel (hk : 0 < k) [Fact (0 < k)] (J : Finset ℤ)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {a b : α → Heis k} {u v : α → HorizontalSpace k} {κ : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hκ : StronglyMeasurable κ) {B C : ℝ} (hC0 : 0 ≤ C)
    (hκB : ∀ t, |κ t| ≤ B)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖)
    (hu1 : ∀ t, ‖u t‖ ≤ 1) (hv1 : ∀ t, ‖v t‖ ≤ 1) :
    Integrable (fun t => κ t * comparisonKernel hk J (a t) (b t) (u t) (v t)) μ := by
  refine Integrable.of_bound (hκ.mul (stronglyMeasurable_comparisonKernel hk J ha hb hu
    hv)).aestronglyMeasurable (B * C) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hκB t) (abs_comparisonKernel_le_of_norm_le_one hk hC0 hC J _ _ (hu1 t)
    (hv1 t)) (abs_nonneg _) ((abs_nonneg _).trans (hκB t))

def comparisonField (hk : 0 < k) (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k) :
    HorizontalFields k :=
  ∑ j ∈ J, ((auxiliaryField hk j).synthesis hk (auxiliaryVector hk j x e) -
    layerField hk j (layerVector j x e))

theorem inner_comparisonField (hk : 0 < k) (J : Finset ℤ) (x : Heis k)
    (e : HorizontalSpace k) (y : Heis k) (e' : HorizontalSpace k) :
    inner ℝ (comparisonField hk J x e y) e' = comparisonKernel hk J y x e' e := by
  rw [comparisonField, sum_apply_fields, sum_inner, comparisonKernel]
  refine Finset.sum_congr rfl fun j _ => ?_
  show inner ℝ ((ContinuousLinearMap.adjoint (auxiliaryOperator hk j y))
    (auxiliaryVector hk j x e) - layerField hk j (layerVector j x e) y) e' = _
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_layerField hk,
    auxiliaryOperator_apply, real_inner_comm (auxiliaryVector hk j y e')]

theorem norm_comparisonField_le (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y : Heis k) (e e' : HorizontalSpace k),
      |comparisonKernel hk J x y e e'| ≤ C * ‖e‖ * ‖e'‖) (J : Finset ℤ) (x : Heis k)
    (e : HorizontalSpace k) (y : Heis k) : ‖comparisonField hk J x e y‖ ≤ C * ‖e‖ := by
  refine norm_le_of_abs_inner_le (by positivity) fun e' => ?_
  rw [inner_comparisonField]
  refine (hC J y x e' e).trans (le_of_eq ?_)
  ring

theorem norm_comparisonField_sub_le (hk : 0 < k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (J : Finset ℤ) (x y y' : Heis k) (r : ℝ), 0 < r → r ≤ heisDist x y →
      r ≤ heisDist x y' → ∀ e e' : HorizontalSpace k, |comparisonKernel hk J x y e e' -
        comparisonKernel hk J x y' e e'| ≤ C * ‖e‖ * ‖e'‖ * (heisDist y y' / r))
    (J : Finset ℤ) (x : Heis k) (e : HorizontalSpace k) {y y' : Heis k} {r : ℝ} (hr : 0 < r)
    (hy : r ≤ heisDist x y) (hy' : r ≤ heisDist x y') :
    ‖comparisonField hk J x e y - comparisonField hk J x e y'‖ ≤
      C * ‖e‖ * (heisDist y y' / r) := by
  have hd : 0 ≤ heisDist y y' / r := div_nonneg (heisDist_nonneg _ _) hr.le
  refine norm_le_of_abs_inner_le (by positivity) fun e' => ?_
  rw [inner_sub_left, inner_comparisonField, inner_comparisonField,
    comparisonKernel_symm hk J x y e e', comparisonKernel_symm hk J x y' e e']
  refine (hC J x y y' r hr hy hy' e e').trans (le_of_eq ?_)
  ring

theorem auxiliaryEnergy_sub_layerEnergy_eq (hk : 0 < k) (J : Finset ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) {σ : Heis k → HorizontalSpace k}
    {m : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m) :
    auxiliaryEnergy hk J Λ - layerEnergy hk J Λ =
      ∫ x, ∫ y, comparisonKernel hk J y x (σ y) (σ x) ∂m ∂m := by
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
  have e2 : ∀ x e, inner ℝ ((∑ j ∈ J, (G j - H j)) x) e = Λ (comparisonField hk J x e) := by
    intro x e
    rw [comparisonField, sum_apply_fields, sum_inner, map_sum]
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
  rw [e1, hrep]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show inner ℝ (σ x) _ = _
  rw [real_inner_comm, e2, hrep]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show inner ℝ (σ y) _ = _
  rw [real_inner_comm, inner_comparisonField]

end

end B0197
