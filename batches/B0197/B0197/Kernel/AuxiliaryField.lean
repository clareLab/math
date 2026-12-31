module

public import B0197.Kernel.AuxiliaryKernel
public import B0197.Kernel.OperatorField
public import B0197.Kernel.DyadicSum

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem layerVector_add (hk : 0 < k) (j : ℤ) (x : Heis k) (e e' : HorizontalSpace k) :
    layerVector j x (e + e') = layerVector j x e + layerVector j x e' :=
  ext_inner_right ℝ fun b => by
    rw [inner_add_left, ← inner_layerField hk, ← inner_layerField hk, ← inner_layerField hk,
      inner_add_right]

theorem layerVector_smul (hk : 0 < k) (j : ℤ) (x : Heis k) (c : ℝ) (e : HorizontalSpace k) :
    layerVector j x (c • e) = c • layerVector j x e :=
  ext_inner_right ℝ fun b => by
    rw [real_inner_smul_left, ← inner_layerField hk, ← inner_layerField hk, real_inner_smul_right]

def layerOperator (hk : 0 < k) (j : ℤ) (x : Heis k) :
    HorizontalSpace k →L[ℝ] Lp ℝ 2 (volume : Measure (Heis k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := layerVector j x
      map_add' := layerVector_add hk j x
      map_smul' := layerVector_smul hk j x }

theorem layerOperator_apply (hk : 0 < k) (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    layerOperator hk j x e = layerVector j x e := rfl

abbrev AuxiliarySpace (k : ℕ) :=
  Lp (Lp ℝ 2 (volume : Measure (Heis k))) 2 (auxiliaryMeasure k)

theorem map_prod_chart {r : ℝ} (hr : 0 < r) (x : Heis k) :
    Measure.map (Prod.map (chart r x) id) (auxiliaryMeasure k) =
      ENNReal.ofReal (r ^ (2 * k + 2)) • auxiliaryMeasure k := by
  rw [auxiliaryMeasure, ← Measure.map_prod_map _ _ (measurable_chart r x) measurable_id,
    map_chart hr, Measure.map_id, Measure.prod_smul_left]

theorem integrable_comp_chart_prod {r : ℝ} (hr : 0 < r) (x : Heis k)
    {F : Heis k × CoordinateSpace k → ℝ} (hF : Integrable F (auxiliaryMeasure k)) :
    Integrable (fun p => F (chart r x p.1, p.2)) (auxiliaryMeasure k) := by
  have hF' : AEStronglyMeasurable F
      (Measure.map (Prod.map (chart r x) id) (auxiliaryMeasure k)) := by
    rw [map_prod_chart hr]
    exact hF.aestronglyMeasurable.smul_measure _
  refine (integrable_map_measure hF' ((measurable_chart r x).prodMap
    measurable_id).aemeasurable).1 ?_
  rw [map_prod_chart hr]
  exact hF.smul_measure ENNReal.ofReal_ne_top

def auxiliaryWeight (j : ℤ) (x : Heis k) (p : Heis k × CoordinateSpace k) : ℝ :=
  (scale j)⁻¹ ^ (k + 1) / √(auxiliaryMass k) * auxiliaryProfile (chart (scale j) x p.1) p.2

theorem integrable_auxiliaryWeight (hk : 0 < k) (j : ℤ) (x : Heis k) :
    Integrable (auxiliaryWeight j x) (auxiliaryMeasure k) := by
  have h := integrable_comp_chart_prod (scale_pos j) x (integrable_auxiliary hk
    continuous_auxiliaryProfile (fun p => abs_auxiliaryProfile_le p.1 p.2)
    (fun p hp => auxiliaryProfile_eq_zero hk hp p.2))
  exact h.const_mul ((scale j)⁻¹ ^ (k + 1) / √(auxiliaryMass k))

theorem integrable_auxiliaryWeight_sq (hk : 0 < k) (j : ℤ) (x : Heis k) :
    Integrable (fun p => auxiliaryWeight j x p ^ 2) (auxiliaryMeasure k) := by
  have h := integrable_comp_chart_prod (scale_pos j) x (integrable_auxiliary_mul hk 1)
  refine (h.const_mul (((scale j)⁻¹ ^ (k + 1) / √(auxiliaryMass k)) ^ 2)).congr
    (ae_of_all _ fun p => ?_)
  simp only [auxiliaryWeight, mul_one]
  ring

theorem memLp_auxiliaryVector (hk : 0 < k) (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    MemLp (fun p => auxiliaryWeight j x p • layerVector 0 1 e) 2 (auxiliaryMeasure k) := by
  have hm : AEStronglyMeasurable (fun p => auxiliaryWeight j x p • layerVector 0 1 e)
      (auxiliaryMeasure k) :=
    (integrable_auxiliaryWeight hk j x).aestronglyMeasurable.smul aestronglyMeasurable_const
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine ((integrable_auxiliaryWeight_sq hk j x).mul_const (‖layerVector 0 1 e‖ ^ 2)).congr
    (ae_of_all _ fun p => ?_)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

def auxiliaryVector (hk : 0 < k) (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    AuxiliarySpace k :=
  (memLp_auxiliaryVector hk j x e).toLp _

theorem integral_auxiliaryWeight_mul (hk : 0 < k) (j : ℤ) (x y : Heis k) :
    ∫ p, auxiliaryWeight j x p * auxiliaryWeight j y p ∂auxiliaryMeasure k =
      auxiliaryKernel k (dilation (scale j)⁻¹ (x⁻¹ * y)) := by
  have hr := scale_pos j
  have hm := auxiliaryMass_pos hk
  set r := scale j
  set u := dilation r⁻¹ (x⁻¹ * y)
  set c := r⁻¹ ^ (k + 1) / √(auxiliaryMass k)
  have hc2 : c ^ 2 * r ^ (2 * k + 2) = (auxiliaryMass k)⁻¹ := by
    rw [div_pow, Real.sq_sqrt hm.le, ← pow_mul, inv_pow, show (k + 1) * 2 = 2 * k + 2 by ring,
      div_mul_eq_mul_div, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_div]
  have e1 : (fun p => auxiliaryWeight j x p * auxiliaryWeight j y p) = fun p =>
      c ^ 2 * (fun q : Heis k × CoordinateSpace k =>
        auxiliaryProfile q.1 q.2 * auxiliaryProfile (q.1 * u) q.2) (chart r x p.1, p.2) := by
    funext p
    simp only [auxiliaryWeight]
    rw [chart_eq_chart_mul r x y p.1]
    ring
  rw [e1, integral_const_mul,
    integral_comp_chart_prod hr x (integrable_auxiliary_mul hk u).aestronglyMeasurable,
    auxiliaryKernel, ← mul_assoc, hc2]

theorem inner_auxiliaryVector (hk : 0 < k) (j : ℤ) (x y : Heis k) (e e' : HorizontalSpace k) :
    inner ℝ (auxiliaryVector hk j x e) (auxiliaryVector hk j y e') =
      auxiliaryKernel k (dilation (scale j)⁻¹ (x⁻¹ * y)) *
        inner ℝ (layerVector 0 1 e) (layerVector 0 1 e') := by
  rw [auxiliaryVector, auxiliaryVector, L2.inner_def]
  have h1 := (memLp_auxiliaryVector hk j x e).coeFn_toLp
  have h2 := (memLp_auxiliaryVector hk j y e').coeFn_toLp
  have e2 : ∀ᵐ p ∂auxiliaryMeasure k,
      inner ℝ ((memLp_auxiliaryVector hk j x e).toLp _ p)
        ((memLp_auxiliaryVector hk j y e').toLp _ p) =
      auxiliaryWeight j x p * auxiliaryWeight j y p *
        inner ℝ (layerVector 0 1 e) (layerVector 0 1 e') := by
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [integral_congr_ae e2, integral_mul_const, integral_auxiliaryWeight_mul hk]

theorem auxiliaryVector_add (hk : 0 < k) (j : ℤ) (x : Heis k) (e e' : HorizontalSpace k) :
    auxiliaryVector hk j x (e + e') = auxiliaryVector hk j x e + auxiliaryVector hk j x e' := by
  rw [auxiliaryVector, auxiliaryVector, auxiliaryVector, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply]
  rw [layerVector_add hk, smul_add]

theorem auxiliaryVector_smul (hk : 0 < k) (j : ℤ) (x : Heis k) (c : ℝ) (e : HorizontalSpace k) :
    auxiliaryVector hk j x (c • e) = c • auxiliaryVector hk j x e := by
  rw [auxiliaryVector, auxiliaryVector, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun p => ?_)
  simp only [Pi.smul_apply]
  rw [layerVector_smul hk, smul_comm]

def auxiliaryOperator (hk : 0 < k) (j : ℤ) (x : Heis k) :
    HorizontalSpace k →L[ℝ] AuxiliarySpace k :=
  LinearMap.toContinuousLinearMap
    { toFun := auxiliaryVector hk j x
      map_add' := auxiliaryVector_add hk j x
      map_smul' := auxiliaryVector_smul hk j x }

theorem auxiliaryOperator_apply (hk : 0 < k) (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    auxiliaryOperator hk j x e = auxiliaryVector hk j x e := rfl

theorem norm_auxiliaryVector (hk : 0 < k) (j : ℤ) (x : Heis k) (e : HorizontalSpace k) :
    ‖auxiliaryVector hk j x e‖ = ‖layerVector 0 1 e‖ := by
  have h : ‖auxiliaryVector hk j x e‖ ^ 2 = ‖layerVector 0 1 e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_auxiliaryVector,
      inv_mul_cancel, dilation_one, auxiliaryKernel_one hk, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_auxiliaryVector_sub_sq_le (hk : 0 < k) (j : ℤ) (e : HorizontalSpace k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x x' : Heis k,
      ‖auxiliaryVector hk j x' e - auxiliaryVector hk j x e‖ ^ 2 ≤ C * heisDist x' x := by
  obtain ⟨A, hA0, hA⟩ := exists_auxiliaryKernel_lipschitz hk
  have hr := scale_pos j
  have hS0 : 0 ≤ ‖layerVector 0 1 e‖ ^ 2 := sq_nonneg _
  refine ⟨2 * ‖layerVector 0 1 e‖ ^ 2 * A * (scale j)⁻¹, by positivity, fun x x' => ?_⟩
  rw [norm_sub_sq_real, norm_auxiliaryVector, inner_auxiliaryVector, norm_auxiliaryVector,
    real_inner_self_eq_norm_sq]
  have h1 := hA (dilation (scale j)⁻¹ (x'⁻¹ * x)) 1
  rw [auxiliaryKernel_one hk, heisDist_comm, heisDist_one_dilation hk hr] at h1
  have h2 := (abs_le.1 h1).2
  nlinarith [mul_le_mul_of_nonneg_left h2 hS0]

theorem continuous_auxiliaryVector (hk : 0 < k) (j : ℤ) (e : HorizontalSpace k) :
    Continuous fun x => auxiliaryVector hk j x e := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨C, hC0, hC⟩ := norm_auxiliaryVector_sub_sq_le hk j e
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun x' => √(C * dist x' x)) (𝓝 x) (𝓝 0) := by
    have h0 : Tendsto (fun x' : Heis k => dist x' x) (𝓝 x) (𝓝 (dist x x)) :=
      tendsto_id.dist tendsto_const_nhds
    have h := (h0.const_mul C).sqrt
    rwa [dist_self, mul_zero, Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x' => ?_) ht
  rw [dist_eq_heisDist]
  exact Real.le_sqrt_of_sq_le (hC x x')

theorem inner_auxiliaryVector_eq_zero (hk : 0 < k) {j : ℤ} {x y : Heis k}
    (h : scale j / 4 ≤ heisDist x y) (e e' : HorizontalSpace k) :
    inner ℝ (auxiliaryVector hk j x e) (auxiliaryVector hk j y e') = 0 := by
  have hr := scale_pos j
  rw [inner_auxiliaryVector, auxiliaryKernel_eq_zero hk, zero_mul]
  rw [heisDist_one_dilation hk hr, le_inv_mul_iff₀ hr]
  linarith

def auxiliaryField (hk : 0 < k) (j : ℤ) : OperatorField k (AuxiliarySpace k) where
  toFun := auxiliaryOperator hk j
  continuous_apply e := continuous_auxiliaryVector hk j e
  bound := ‖layerOperator hk 0 1‖
  norm_le x := (auxiliaryOperator hk j x).opNorm_le_bound (norm_nonneg _) fun e => by
    rw [auxiliaryOperator_apply, norm_auxiliaryVector, ← layerOperator_apply hk]
    exact (layerOperator hk 0 1).le_opNorm e
  range := scale j / 4
  inner_eq_zero x y e e' h := inner_auxiliaryVector_eq_zero hk h e e'

def auxiliaryTransform (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) :
    AuxiliarySpace k :=
  (auxiliaryField hk j).transform hk Λ

def auxiliaryEnergy (hk : 0 < k) (J : Finset ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) : ℝ :=
  ∑ j ∈ J, ‖auxiliaryTransform hk j Λ‖ ^ 2

theorem norm_auxiliaryTransform_sq (hk : 0 < k) (j : ℤ)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {m : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m) :
    ‖auxiliaryTransform hk j Λ‖ ^ 2 = ∫ x, ∫ y, auxiliaryKernel k
      (dilation (scale j)⁻¹ (y⁻¹ * x)) * inner ℝ (layerVector 0 1 (σ y)) (layerVector 0 1 (σ x))
        ∂m ∂m := by
  rw [auxiliaryTransform, OperatorField.norm_transform_sq hk _ hrep]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  exact inner_auxiliaryVector hk j y x (σ y) (σ x)

end

end B0197
