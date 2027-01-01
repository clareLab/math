module

public import B0206.Base.Homogeneous.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace B0206.Base

namespace HomogeneousGroup

open MeasureTheory Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [HomogeneousGroup E m]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def distributionalDerivative (v : EuclideanSpace ℝ (Fin m)) (g : E → F)
    (φ : E → ℝ) : F :=
  -∫ x, leftInvariantField v φ x • g x

theorem integral_smul_horizontalTranslate (φ : E → ℝ) (g : E → F)
    (v : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    ∫ x, φ x • g (groupMul x (horizontal (s • v))) =
      ∫ y, φ (groupMul y (horizontal (-s • v))) • g y := by
  have h := integral_groupMul_right (horizontal (s • v))
    (fun y => φ (groupMul y (horizontal (-s • v))) • g y)
  simp only [groupMul_horizontal_neg] at h
  exact h

theorem mem_horizontalTranslationImage {K : Set E} {v : EuclideanSpace ℝ (Fin m)} {a b s : ℝ}
    (hs : s ∈ Icc a b) {y : E} (hy : groupMul y (horizontal (-s • v)) ∈ K) :
    y ∈ (fun p : E × ℝ => groupMul p.1 (horizontal (p.2 • v))) '' (K ×ˢ Icc a b) :=
  ⟨(groupMul y (horizontal (-s • v)), s), ⟨hy, hs⟩, by
    simp only
    rw [groupMul_horizontal_add, neg_add_cancel, groupMul_horizontal_zero]⟩

theorem hasDerivAt_integral_horizontalTranslate {g : E → F} (hg : Continuous g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin m))
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, φ x • g (groupMul x (horizontal (s • v))))
      (distributionalDerivative v (fun x => g (groupMul x (horizontal (t • v)))) φ) t := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := exists_bound_leftInvariantField hφ hφc v
  set K := (fun p : E × ℝ => groupMul p.1 (horizontal (p.2 • v))) ''
    (tsupport φ ×ˢ Icc (t - 1) (t + 1)) with hK
  have hKc : IsCompact K := (hφc.isCompact.prod isCompact_Icc).image
    (continuous_horizontalTranslation v)
  have hball : ∀ s ∈ Metric.ball t 1, s ∈ Icc (t - 1) (t + 1) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith, by linarith⟩
  have hcont : ∀ s : ℝ, Continuous fun y : E => groupMul y (horizontal (-s • v)) :=
    fun s => continuous_groupMul_right _
  have hF_int : Integrable fun y => φ (groupMul y (horizontal (-t • v))) • g y := by
    refine ((hφ.continuous.comp (hcont t)).smul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun y hy => ?_)
    have h1 : φ (groupMul y (horizontal (-t • v))) = 0 := by
      by_contra h0
      exact hy (mem_horizontalTranslationImage (hball t (Metric.mem_ball_self one_pos))
        (subset_tsupport φ h0))
    show φ (groupMul y (horizontal (-t • v))) • g y = 0
    rw [h1, zero_smul]
  have hderiv : ∀ (y : E) (s : ℝ),
      HasDerivAt (fun s : ℝ => φ (groupMul y (horizontal (-s • v))) • g y)
      ((-leftInvariantField v φ (groupMul y (horizontal (-s • v)))) • g y) s := by
    intro y s
    have h := (hasDerivAt_horizontalLine hφd y v (-s)).comp s (hasDerivAt_neg s)
    rw [mul_neg_one] at h
    exact h.smul_const (g y)
  have hbound : ∀ y, ∀ s ∈ Metric.ball t 1,
      ‖(-leftInvariantField v φ (groupMul y (horizontal (-s • v)))) • g y‖ ≤
        K.indicator (fun y => C * ‖g y‖) y := by
    intro y s hs
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [indicator_of_notMem hy]
      have h0 : leftInvariantField v φ (groupMul y (horizontal (-s • v))) = 0 := by
        by_contra h1
        exact hy (mem_horizontalTranslationImage (hball s hs)
          (support_leftInvariantField_subset φ v h1))
      rw [h0, neg_zero, zero_smul, norm_zero]
  have hbi : Integrable (K.indicator fun y => C * ‖g y‖) :=
    (integrable_indicator_iff hKc.measurableSet).2
      ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact hKc)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => φ (groupMul y (horizontal (-s • v))) • g y)
    (F' := fun s y => (-leftInvariantField v φ (groupMul y (horizontal (-s • v)))) • g y)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => ((hφ.continuous.comp (hcont s)).smul hg).aestronglyMeasurable)
    hF_int
    ((((continuous_leftInvariantField hφ v).comp (hcont t)).neg.smul hg).aestronglyMeasurable)
    (Eventually.of_forall hbound) hbi (Eventually.of_forall fun y s _ => hderiv y s)
  have hfun : (fun s : ℝ => ∫ x, φ x • g (groupMul x (horizontal (s • v)))) =
      fun s : ℝ => ∫ y, φ (groupMul y (horizontal (-s • v))) • g y :=
    funext fun s => integral_smul_horizontalTranslate φ g v s
  rw [hfun]
  convert key.2 using 1
  simp only [distributionalDerivative]
  rw [integral_smul_horizontalTranslate, ← integral_neg]
  simp only [neg_smul]

theorem integrable_smul_of_hasCompactSupport {g : E → F} (hg : Continuous g)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable fun x => φ x • g x :=
  (hφ.smul hg).integrable_of_hasCompactSupport (hφc.smul_right (f' := g))

theorem tendsto_slope_distributionalDerivative {g : E → F} (hg : Continuous g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x, φ x • (g (groupMul x (horizontal (t • v))) - g x))
      (𝓝[≠] 0) (𝓝 (distributionalDerivative v g φ)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_integral_horizontalTranslate hg hφ hφc v 0)
  simp only [groupMul_horizontal_zero, zero_add] at h
  refine Tendsto.congr (fun t => ?_) h
  rw [← integral_sub (integrable_smul_of_hasCompactSupport
    (g := fun x => g (groupMul x (horizontal (t • v))))
    (hg.comp (continuous_groupMul_right (horizontal (t • v)))) hφ.continuous hφc)
    (integrable_smul_of_hasCompactSupport hg hφ.continuous hφc)]
  simp only [smul_sub]

theorem norm_distributionalDerivative_le {g : E → F} (hg : Continuous g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {v : EuclideanSpace ℝ (Fin m)}
    {L : ℝ} (hL : ∀ x t, ‖g (groupMul x (horizontal (t • v))) - g x‖ ≤ L * |t|) :
    ‖distributionalDerivative v g φ‖ ≤ L * ∫ x, |φ x| := by
  have hφi : Integrable fun x => |φ x| :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).abs
  refine le_of_tendsto (tendsto_slope_distributionalDerivative hg hφ hφc v).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have ht' : 0 < |t| := abs_pos.2 ht0
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  have hle : ‖∫ x, φ x • (g (groupMul x (horizontal (t • v))) - g x)‖ ≤
      ∫ x, |φ x| * (L * |t|) := by
    refine norm_integral_le_of_norm_le (hφi.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL x t) (abs_nonneg _)
  rw [integral_mul_const] at hle
  calc |t|⁻¹ * ‖∫ x, φ x • (g (groupMul x (horizontal (t • v))) - g x)‖
      ≤ |t|⁻¹ * ((∫ x, |φ x|) * (L * |t|)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht'.le)
    _ = L * ∫ x, |φ x| := by
      have h0 : |t| ≠ 0 := ht'.ne'
      field_simp

theorem distributionalDerivative_const {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin m)) (c : F) :
    distributionalDerivative v (fun _ => c) φ = 0 :=
  (hasDerivAt_integral_horizontalTranslate continuous_const hφ hφc v 0).unique
    (hasDerivAt_const (0 : ℝ) (∫ x, φ x • c))

theorem distributionalDerivative_add {g₁ g₂ : E → F} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : EuclideanSpace ℝ (Fin m)) :
    distributionalDerivative v (fun x => g₁ x + g₂ x) φ =
      distributionalDerivative v g₁ φ + distributionalDerivative v g₂ φ := by
  have hX := continuous_leftInvariantField hφ v
  have hXc := hasCompactSupport_leftInvariantField hφc v
  simp only [distributionalDerivative, smul_add]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg₁ hX hXc)
    (integrable_smul_of_hasCompactSupport hg₂ hX hXc), neg_add]

theorem distributionalDerivative_sub {g₁ g₂ : E → F} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : EuclideanSpace ℝ (Fin m)) :
    distributionalDerivative v (fun x => g₁ x - g₂ x) φ =
      distributionalDerivative v g₁ φ - distributionalDerivative v g₂ φ := by
  have hX := continuous_leftInvariantField hφ v
  have hXc := hasCompactSupport_leftInvariantField hφc v
  simp only [distributionalDerivative, smul_sub]
  rw [integral_sub (integrable_smul_of_hasCompactSupport hg₁ hX hXc)
    (integrable_smul_of_hasCompactSupport hg₂ hX hXc)]
  abel

theorem distributionalDerivative_add_left (v w : EuclideanSpace ℝ (Fin m)) {g : E → F}
    (hg : Continuous g) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    distributionalDerivative (v + w) g φ =
      distributionalDerivative v g φ + distributionalDerivative w g φ := by
  simp only [distributionalDerivative, leftInvariantField_add_left, add_smul]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg (continuous_leftInvariantField hφ v)
    (hasCompactSupport_leftInvariantField hφc v)) (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hφ w) (hasCompactSupport_leftInvariantField hφc w)), neg_add]

theorem distributionalDerivative_smul_left (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) (g : E → F)
    (φ : E → ℝ) :
    distributionalDerivative (c • v) g φ = c • distributionalDerivative v g φ := by
  simp only [distributionalDerivative, leftInvariantField_smul_left, smul_assoc]
  rw [integral_smul, smul_neg]

theorem distributionalDerivative_sum_left {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin m)) {g : E → F} (hg : Continuous g) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    distributionalDerivative (∑ i ∈ s, v i) g φ = ∑ i ∈ s, distributionalDerivative (v i) g φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := distributionalDerivative_smul_left (0 : ℝ) 0 g φ
    rwa [zero_smul, zero_smul] at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, distributionalDerivative_add_left _ _ hg hφ hφc,
      ih]

theorem distributionalDerivative_add_right (v : EuclideanSpace ℝ (Fin m)) {g : E → F}
    (hg : Continuous g) {φ ψ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    distributionalDerivative v g (φ + ψ) =
      distributionalDerivative v g φ + distributionalDerivative v g ψ := by
  simp only [distributionalDerivative, leftInvariantField_add (hφ.differentiable one_ne_zero)
    (hψ.differentiable one_ne_zero), add_smul]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg (continuous_leftInvariantField hφ v)
    (hasCompactSupport_leftInvariantField hφc v)) (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hψ v) (hasCompactSupport_leftInvariantField hψc v)), neg_add]

theorem distributionalDerivative_smul_right (v : EuclideanSpace ℝ (Fin m)) (g : E → F) (c : ℝ)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) :
    distributionalDerivative v g (c • φ) = c • distributionalDerivative v g φ := by
  simp only [distributionalDerivative, leftInvariantField_smul c hφ, smul_assoc]
  rw [integral_smul, smul_neg]

theorem map_distributionalDerivative [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (T : F →L[ℝ] G) {g : E → F} (hg : Continuous g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin m)) :
    T (distributionalDerivative v g φ) = distributionalDerivative v (fun x => T (g x)) φ := by
  simp only [distributionalDerivative, map_neg]
  rw [← T.integral_comp_comm (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hφ v) (hasCompactSupport_leftInvariantField hφc v))]
  simp only [map_smul]

theorem distributionalDerivative_comp_horizontal (v : EuclideanSpace ℝ (Fin m)) (g : E → F)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    distributionalDerivative v (fun x => g (groupMul x (horizontal (t • v)))) φ =
      distributionalDerivative v g (fun y => φ (groupMul y (horizontal (-t • v)))) := by
  simp only [distributionalDerivative]
  rw [leftInvariantField_comp_horizontal_fun (hφ.differentiable one_ne_zero) v (-t)]
  congr 1
  rw [← integral_groupMul_right (horizontal (t • v))
    (fun y => leftInvariantField v φ (groupMul y (horizontal (-t • v))) • g y)]
  simp only [groupMul_horizontal_neg]

end HomogeneousGroup

end B0206.Base
