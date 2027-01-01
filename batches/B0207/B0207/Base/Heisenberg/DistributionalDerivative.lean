module

public import B0207.Base.Heisenberg.LeftInvariantField
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace B0207

open MeasureTheory Filter Topology Set

theorem continuous_realHeisenbergMul_right (h : ℝ × ℝ × ℝ) :
    Continuous fun g => realHeisenbergMul g h := by
  unfold realHeisenbergMul
  fun_prop

theorem continuous_horizontalSweep (v : ℝ × ℝ) :
    Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => realHeisenbergMul p.1 (horizontalPoint (p.2 • v)) := by
  unfold realHeisenbergMul horizontalPoint
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def distributionalDerivative (v : ℝ × ℝ) (g : ℝ × ℝ × ℝ → E)
    (φ : ℝ × ℝ × ℝ → ℝ) : E :=
  -∫ x, leftInvariantField v φ x • g x

theorem integral_smul_horizontalTranslate (φ : ℝ × ℝ × ℝ → ℝ) (g : ℝ × ℝ × ℝ → E)
    (v : ℝ × ℝ) (s : ℝ) :
    ∫ x, φ x • g (realHeisenbergMul x (horizontalPoint (s • v))) =
      ∫ y, φ (realHeisenbergMul y (horizontalPoint (-s • v))) • g y := by
  have h := integral_realHeisenbergMul_right (horizontalPoint (s • v))
    (fun y => φ (realHeisenbergMul y (horizontalPoint (-s • v))) • g y)
  simp only [realHeisenbergMul_horizontalPoint_neg] at h
  exact h

theorem mem_horizontalSweep {K : Set (ℝ × ℝ × ℝ)} {v : ℝ × ℝ} {a b s : ℝ} (hs : s ∈ Icc a b)
    {y : ℝ × ℝ × ℝ} (hy : realHeisenbergMul y (horizontalPoint (-s • v)) ∈ K) :
    y ∈ (fun p : (ℝ × ℝ × ℝ) × ℝ => realHeisenbergMul p.1 (horizontalPoint (p.2 • v))) ''
      (K ×ˢ Icc a b) :=
  ⟨(realHeisenbergMul y (horizontalPoint (-s • v)), s), ⟨hy, hs⟩, by
    simp only
    rw [realHeisenbergMul_horizontalPoint_add, neg_add_cancel,
      realHeisenbergMul_horizontalPoint_zero]⟩

theorem hasDerivAt_integral_horizontalTranslate {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : ℝ × ℝ)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, φ x • g (realHeisenbergMul x (horizontalPoint (s • v))))
      (distributionalDerivative v (fun x => g (realHeisenbergMul x (horizontalPoint (t • v)))) φ)
      t := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := exists_bound_leftInvariantField hφ hφc v
  set K := (fun p : (ℝ × ℝ × ℝ) × ℝ => realHeisenbergMul p.1 (horizontalPoint (p.2 • v))) ''
    (tsupport φ ×ˢ Icc (t - 1) (t + 1)) with hK
  have hKc : IsCompact K := (hφc.isCompact.prod isCompact_Icc).image
    (continuous_horizontalSweep v)
  have hball : ∀ s ∈ Metric.ball t 1, s ∈ Icc (t - 1) (t + 1) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith, by linarith⟩
  have hcont : ∀ s : ℝ, Continuous fun y => realHeisenbergMul y (horizontalPoint (-s • v)) :=
    fun s => continuous_realHeisenbergMul_right _
  have hF_int : Integrable fun y => φ (realHeisenbergMul y (horizontalPoint (-t • v))) • g y := by
    refine ((hφ.continuous.comp (hcont t)).smul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun y hy => ?_)
    have h1 : φ (realHeisenbergMul y (horizontalPoint (-t • v))) = 0 := by
      by_contra h0
      exact hy (mem_horizontalSweep (hball t (Metric.mem_ball_self one_pos))
        (subset_tsupport φ h0))
    show φ (realHeisenbergMul y (horizontalPoint (-t • v))) • g y = 0
    rw [h1, zero_smul]
  have hderiv : ∀ (y : ℝ × ℝ × ℝ) (s : ℝ),
      HasDerivAt (fun s : ℝ => φ (realHeisenbergMul y (horizontalPoint (-s • v))) • g y)
      ((-leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (-s • v)))) • g y) s := by
    intro y s
    have h := (hasDerivAt_horizontalLine hφd y v (-s)).comp s (hasDerivAt_neg s)
    rw [mul_neg_one] at h
    exact h.smul_const (g y)
  have hbound : ∀ y, ∀ s ∈ Metric.ball t 1,
      ‖(-leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (-s • v)))) • g y‖ ≤
        K.indicator (fun y => C * ‖g y‖) y := by
    intro y s hs
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [indicator_of_notMem hy]
      have h0 : leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (-s • v))) = 0 := by
        by_contra h1
        exact hy (mem_horizontalSweep (hball s hs) (support_leftInvariantField_subset φ v h1))
      rw [h0, neg_zero, zero_smul, norm_zero]
  have hbi : Integrable (K.indicator fun y => C * ‖g y‖) :=
    (integrable_indicator_iff hKc.measurableSet).2
      ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact hKc)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => φ (realHeisenbergMul y (horizontalPoint (-s • v))) • g y)
    (F' := fun s y => (-leftInvariantField v φ (realHeisenbergMul y (horizontalPoint (-s • v)))) •
      g y)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => ((hφ.continuous.comp (hcont s)).smul hg).aestronglyMeasurable)
    hF_int
    ((((continuous_leftInvariantField hφ v).comp (hcont t)).neg.smul hg).aestronglyMeasurable)
    (Eventually.of_forall hbound) hbi (Eventually.of_forall fun y s _ => hderiv y s)
  have hfun : (fun s : ℝ => ∫ x, φ x • g (realHeisenbergMul x (horizontalPoint (s • v)))) =
      fun s : ℝ => ∫ y, φ (realHeisenbergMul y (horizontalPoint (-s • v))) • g y :=
    funext fun s => integral_smul_horizontalTranslate φ g v s
  rw [hfun]
  convert key.2 using 1
  simp only [distributionalDerivative]
  rw [integral_smul_horizontalTranslate, ← integral_neg]
  simp only [neg_smul]

theorem integrable_smul_of_hasCompactSupport {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable fun x => φ x • g x :=
  (hφ.smul hg).integrable_of_hasCompactSupport (hφc.smul_right (f' := g))

theorem tendsto_slope_distributionalDerivative {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : ℝ × ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x, φ x • (g (realHeisenbergMul x (horizontalPoint (t • v))) -
      g x)) (𝓝[≠] 0) (𝓝 (distributionalDerivative v g φ)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_integral_horizontalTranslate hg hφ hφc v 0)
  simp only [realHeisenbergMul_horizontalPoint_zero, zero_add] at h
  refine Tendsto.congr (fun t => ?_) h
  rw [← integral_sub (integrable_smul_of_hasCompactSupport
    (g := fun x => g (realHeisenbergMul x (horizontalPoint (t • v))))
    (hg.comp (continuous_realHeisenbergMul_right (horizontalPoint (t • v)))) hφ.continuous hφc)
    (integrable_smul_of_hasCompactSupport hg hφ.continuous hφc)]
  simp only [smul_sub]

theorem norm_distributionalDerivative_le {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {v : ℝ × ℝ}
    {L : ℝ} (hL : ∀ x t, ‖g (realHeisenbergMul x (horizontalPoint (t • v))) - g x‖ ≤ L * |t|) :
    ‖distributionalDerivative v g φ‖ ≤ L * ∫ x, |φ x| := by
  have hφi : Integrable fun x => |φ x| :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).abs
  refine le_of_tendsto (tendsto_slope_distributionalDerivative hg hφ hφc v).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have ht' : 0 < |t| := abs_pos.2 ht0
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  have hle : ‖∫ x, φ x • (g (realHeisenbergMul x (horizontalPoint (t • v))) - g x)‖ ≤
      ∫ x, |φ x| * (L * |t|) := by
    refine norm_integral_le_of_norm_le (hφi.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL x t) (abs_nonneg _)
  rw [integral_mul_const] at hle
  calc |t|⁻¹ * ‖∫ x, φ x • (g (realHeisenbergMul x (horizontalPoint (t • v))) - g x)‖
      ≤ |t|⁻¹ * ((∫ x, |φ x|) * (L * |t|)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht'.le)
    _ = L * ∫ x, |φ x| := by
      have h0 : |t| ≠ 0 := ht'.ne'
      field_simp

theorem distributionalDerivative_const {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : ℝ × ℝ) (c : E) :
    distributionalDerivative v (fun _ => c) φ = 0 :=
  (hasDerivAt_integral_horizontalTranslate continuous_const hφ hφc v 0).unique
    (hasDerivAt_const (0 : ℝ) (∫ x, φ x • c))

theorem distributionalDerivative_add {g₁ g₂ : ℝ × ℝ × ℝ → E} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : ℝ × ℝ) :
    distributionalDerivative v (fun x => g₁ x + g₂ x) φ =
      distributionalDerivative v g₁ φ + distributionalDerivative v g₂ φ := by
  have hX := continuous_leftInvariantField hφ v
  have hXc := hasCompactSupport_leftInvariantField hφc v
  simp only [distributionalDerivative, smul_add]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg₁ hX hXc)
    (integrable_smul_of_hasCompactSupport hg₂ hX hXc), neg_add]

theorem distributionalDerivative_sub {g₁ g₂ : ℝ × ℝ × ℝ → E} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (v : ℝ × ℝ) :
    distributionalDerivative v (fun x => g₁ x - g₂ x) φ =
      distributionalDerivative v g₁ φ - distributionalDerivative v g₂ φ := by
  have hX := continuous_leftInvariantField hφ v
  have hXc := hasCompactSupport_leftInvariantField hφc v
  simp only [distributionalDerivative, smul_sub]
  rw [integral_sub (integrable_smul_of_hasCompactSupport hg₁ hX hXc)
    (integrable_smul_of_hasCompactSupport hg₂ hX hXc)]
  abel

theorem distributionalDerivative_add_left (v w : ℝ × ℝ) {g : ℝ × ℝ × ℝ → E}
    (hg : Continuous g) {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    distributionalDerivative (v + w) g φ =
      distributionalDerivative v g φ + distributionalDerivative w g φ := by
  simp only [distributionalDerivative, leftInvariantField_add_left, add_smul]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg (continuous_leftInvariantField hφ v)
    (hasCompactSupport_leftInvariantField hφc v)) (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hφ w) (hasCompactSupport_leftInvariantField hφc w)), neg_add]

theorem distributionalDerivative_smul_left (c : ℝ) (v : ℝ × ℝ) (g : ℝ × ℝ × ℝ → E)
    (φ : ℝ × ℝ × ℝ → ℝ) :
    distributionalDerivative (c • v) g φ = c • distributionalDerivative v g φ := by
  simp only [distributionalDerivative, leftInvariantField_smul_left, smul_assoc]
  rw [integral_smul, smul_neg]

theorem distributionalDerivative_add_right (v : ℝ × ℝ) {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ ψ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    distributionalDerivative v g (φ + ψ) =
      distributionalDerivative v g φ + distributionalDerivative v g ψ := by
  simp only [distributionalDerivative, leftInvariantField_add (hφ.differentiable one_ne_zero)
    (hψ.differentiable one_ne_zero), add_smul]
  rw [integral_add (integrable_smul_of_hasCompactSupport hg (continuous_leftInvariantField hφ v)
    (hasCompactSupport_leftInvariantField hφc v)) (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hψ v) (hasCompactSupport_leftInvariantField hψc v)), neg_add]

theorem distributionalDerivative_smul_right (v : ℝ × ℝ) (g : ℝ × ℝ × ℝ → E) (c : ℝ)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    distributionalDerivative v g (c • φ) = c • distributionalDerivative v g φ := by
  simp only [distributionalDerivative, leftInvariantField_smul c hφ, smul_assoc]
  rw [integral_smul, smul_neg]

theorem map_distributionalDerivative [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {g : ℝ × ℝ × ℝ → E} (hg : Continuous g)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : ℝ × ℝ) :
    T (distributionalDerivative v g φ) = distributionalDerivative v (fun x => T (g x)) φ := by
  simp only [distributionalDerivative, map_neg]
  rw [← T.integral_comp_comm (integrable_smul_of_hasCompactSupport hg
    (continuous_leftInvariantField hφ v) (hasCompactSupport_leftInvariantField hφc v))]
  simp only [map_smul]

end B0207
