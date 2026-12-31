module

public import B0197.Kernel.AuxiliaryField
public import B0197.Kernel.Gram
public import B0197.Calculus.CoordinateDeriv

@[expose] public section

namespace B0197

open Statements MeasureTheory
open scoped ContDiff

noncomputable section

variable {k : ℕ}

def coordinatePoint (w : CoordinateSpace k) : Heis k :=
  ⟨fun i => w (Sum.inl (Sum.inl i)), fun i => w (Sum.inl (Sum.inr i)), w (Sum.inr ())⟩

theorem coordVector_coordinatePoint (w : CoordinateSpace k) :
    coordVector (coordinatePoint w) = w := by
  funext i
  rcases i with (i | i) | u
  · rfl
  · rfl
  · cases u
    rfl

theorem coordinatePoint_coordVector (g : Heis k) : coordinatePoint (coordVector g) = g := rfl

theorem contDiff_coordinatePoint :
    ContDiff ℝ ∞ fun w : CoordinateSpace k => coordEquiv k (coordinatePoint w) := by
  show ContDiff ℝ ∞ fun w : CoordinateSpace k =>
    (((fun i => w (Sum.inl (Sum.inl i)), fun i => w (Sum.inl (Sum.inr i))), w (Sum.inr ())) :
      ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
  exact ((contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Sum.inl (Sum.inl i))).prodMk
    (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Sum.inl (Sum.inr i)))).prodMk
    (contDiff_pi.1 contDiff_id (Sum.inr ()))

def cutoff (k : ℕ) (w : CoordinateSpace k) : ℝ := bump k (coordinatePoint w)

theorem cutoff_coordVector (g : Heis k) : cutoff k (coordVector g) = bump k g := rfl

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff k) := by
  show ContDiff ℝ ∞ fun w => bumpCoord k (coordEquiv k (coordinatePoint w))
  exact (bumpCoord k).contDiff.comp contDiff_coordinatePoint

theorem norm_lt_of_cutoff_ne_zero {w : CoordinateSpace k} (hw : cutoff k w ≠ 0) :
    ‖w‖ < bumpRadius k := by
  have h := norm_coordVector_le (coordinatePoint w)
  rw [coordVector_coordinatePoint] at h
  exact h.trans_lt (norm_coord_lt_of_bump_ne_zero hw)

theorem tsupport_cutoff_subset :
    tsupport (cutoff k) ⊆ Metric.closedBall 0 (bumpRadius k) := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  exact mem_closedBall_zero_iff.2 (norm_lt_of_cutoff_ne_zero hw).le

def rescaledPoint (r : ℝ) (z : Heis k) (w : CoordinateSpace k) : Heis k :=
  z * dilation r (coordinatePoint w)

theorem rescaledPoint_chart {r : ℝ} (hr : 0 < r) (x z : Heis k) :
    rescaledPoint r z (coordVector (chart r x z)) = x := by
  rw [rescaledPoint, coordinatePoint_coordVector, chart, dilation_dilation,
    mul_inv_cancel₀ hr.ne', dilation_one_left, mul_inv_cancel_left]

def localProfile (r : ℝ) (g : Heis k → ℝ) (z : Heis k) (w : CoordinateSpace k) : ℝ :=
  cutoff k w * g (rescaledPoint r z w)

def representationDensity (r : ℝ) (g : Heis k → ℝ) (p : Heis k × CoordinateSpace k) : ℝ :=
  coordinateSecondDeriv (localProfile r g p.1) p.2

theorem contDiff_localProfile {r : ℝ} {g : Heis k → ℝ} {z : Heis k}
    (hg : ContDiff ℝ ∞ fun w => g (rescaledPoint r z w)) :
    ContDiff ℝ ∞ (localProfile r g z) :=
  contDiff_cutoff.mul hg

theorem hasCompactSupport_cutoff : HasCompactSupport (cutoff k) :=
  (isCompact_closedBall 0 (bumpRadius k)).of_isClosed_subset (isClosed_tsupport _)
    tsupport_cutoff_subset

theorem hasCompactSupport_localProfile (r : ℝ) (g : Heis k → ℝ) (z : Heis k) :
    HasCompactSupport (localProfile r g z) :=
  hasCompactSupport_cutoff.mul_right

theorem representationDensity_eq_zero {r : ℝ} {g : Heis k → ℝ} {z : Heis k}
    (hg : ContDiff ℝ ∞ fun w => g (rescaledPoint r z w)) {w : CoordinateSpace k}
    (hw : bumpRadius k < ‖w‖) : representationDensity r g (z, w) = 0 := by
  show coordinateSecondDeriv (localProfile r g z) w = 0
  refine coordinateSecondDeriv_eq_zero (contDiff_localProfile hg) fun hmem => ?_
  have hmem' : w ∈ tsupport fun x => cutoff k x * g (rescaledPoint r z x) := hmem
  have h1 := tsupport_cutoff_subset (tsupport_mul_subset_left hmem')
  rw [mem_closedBall_zero_iff] at h1
  linarith

theorem rampProduct_eq_prod {u w : CoordinateSpace k} (hu : ‖u‖ < bumpRadius k)
    (hw : ‖w‖ ≤ bumpRadius k) : rampProduct (u - w) = ∏ i, max (u i - w i) 0 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  refine clampRamp_eq ?_
  have h1 : |u i| < bumpRadius k := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u i).trans_lt hu
  have h2 : |w i| ≤ bumpRadius k := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w i).trans hw
  have h3 := bumpRadius_lt_half (k := k)
  linarith [(abs_lt.1 h1).2, (abs_le.1 h2).1]

theorem integral_ramp_mul_density {r : ℝ} (hr : 0 < r) {g : Heis k → ℝ} {x z : Heis k}
    (hg : ContDiff ℝ ∞ fun w => g (rescaledPoint r z w)) :
    bump k (chart r x z) * ∫ w in Metric.closedBall (0 : CoordinateSpace k) 1,
      rampProduct (coordVector (chart r x z) - w) * representationDensity r g (z, w) =
      bump k (chart r x z) ^ 2 * g x := by
  by_cases hy : bump k (chart r x z) = 0
  · rw [hy]
    ring
  have hu : ‖coordVector (chart r x z)‖ < bumpRadius k :=
    (norm_coordVector_le _).trans_lt (norm_coord_lt_of_bump_ne_zero hy)
  have hcube : bumpRadius k ≤ 1 := bumpRadius_lt_half.le.trans (by norm_num)
  have h1 : ∫ w in Metric.closedBall (0 : CoordinateSpace k) 1,
      rampProduct (coordVector (chart r x z) - w) * representationDensity r g (z, w) =
      ∫ w, (∏ i, max (coordVector (chart r x z) i - w i) 0) *
        representationDensity r g (z, w) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_]
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      by_cases hw : bumpRadius k < ‖w‖
      · rw [representationDensity_eq_zero hg hw, mul_zero, mul_zero]
      · rw [rampProduct_eq_prod hu (not_lt.1 hw)]
    · have hw' : bumpRadius k < ‖w‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
        linarith
      rw [representationDensity_eq_zero hg hw', mul_zero]
  rw [h1]
  have h2 := integral_prod_posPart_mul_coordinateSecondDeriv (contDiff_localProfile hg)
    (hasCompactSupport_localProfile r g z) (coordVector (chart r x z))
  simp only [representationDensity]
  rw [h2, localProfile, cutoff_coordVector, rescaledPoint_chart hr]
  ring

def gramOperator (hk : 0 < k) : HorizontalSpace k →L[ℝ] HorizontalSpace k :=
  ContinuousLinearMap.adjoint (layerOperator hk 0 1) ∘L layerOperator hk 0 1

theorem inner_gramOperator (hk : 0 < k) (e e' : HorizontalSpace k) :
    inner ℝ e (gramOperator hk e') = inner ℝ (layerVector 0 1 e) (layerVector 0 1 e') := by
  rw [gramOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem gramOperator_injective (hk : 0 < k) : Function.Injective (gramOperator hk) := by
  refine (injective_iff_map_eq_zero (gramOperator hk)).2 fun e he => ?_
  by_contra hne
  have h := layerKernel_self_pos hk 0 1 hne
  rw [← inner_layerVector_eq_layerKernel, ← inner_gramOperator hk, he, inner_zero_right] at h
  exact lt_irrefl _ h

def gramInverse (hk : 0 < k) : HorizontalSpace k →L[ℝ] HorizontalSpace k :=
  LinearMap.toContinuousLinearMap
    (LinearEquiv.ofInjectiveEndo (gramOperator hk : HorizontalSpace k →ₗ[ℝ] _)
      (gramOperator_injective hk)).symm.toLinearMap

theorem gramOperator_gramInverse (hk : 0 < k) (v : HorizontalSpace k) :
    gramOperator hk (gramInverse hk v) = v := by
  have h := (LinearEquiv.ofInjectiveEndo (gramOperator hk : HorizontalSpace k →ₗ[ℝ] _)
    (gramOperator_injective hk)).apply_symm_apply v
  rw [LinearEquiv.coe_ofInjectiveEndo] at h
  exact h

def dualFrame (hk : 0 < k) : HorizontalSpace k →L[ℝ] Lp ℝ 2 (volume : Measure (Heis k)) :=
  layerOperator hk 0 1 ∘L gramInverse hk

theorem inner_layerVector_dualFrame (hk : 0 < k) (e v : HorizontalSpace k) :
    inner ℝ (layerVector 0 1 e) (dualFrame hk v) = inner ℝ e v := by
  rw [dualFrame, ContinuousLinearMap.comp_apply, layerOperator_apply, ← inner_gramOperator hk,
    gramOperator_gramInverse]

def auxiliaryLift (hk : 0 < k) {B : Heis k × CoordinateSpace k → HorizontalSpace k}
    (hB : MemLp B 2 (auxiliaryMeasure k)) : AuxiliarySpace k :=
  ((dualFrame hk).comp_memLp' hB).toLp _

theorem norm_auxiliaryLift_le (hk : 0 < k) {B : Heis k × CoordinateSpace k → HorizontalSpace k}
    (hB : MemLp B 2 (auxiliaryMeasure k)) :
    ‖auxiliaryLift hk hB‖ ≤ ‖dualFrame hk‖ * ‖hB.toLp B‖ := by
  rw [auxiliaryLift]
  have h : ((dualFrame hk).comp_memLp' hB).toLp _ =
      (dualFrame hk).compLp (hB.toLp B) := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [((dualFrame hk).comp_memLp' hB).coeFn_toLp,
      (dualFrame hk).coeFn_compLp (hB.toLp B), hB.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3]
  rw [h]
  exact (dualFrame hk).norm_compLp_le _

theorem memLp_auxiliaryWeight (hk : 0 < k) (j : ℤ) (x : Heis k) :
    MemLp (auxiliaryWeight j x) 2 (auxiliaryMeasure k) :=
  (memLp_two_iff_integrable_sq_norm (integrable_auxiliaryWeight hk j x).aestronglyMeasurable).2
    ((integrable_auxiliaryWeight_sq hk j x).congr (ae_of_all _ fun p => by
      simp only [Real.norm_eq_abs, sq_abs]))

theorem integrable_smul_of_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Heis k × CoordinateSpace k → ℝ}
    {B : Heis k × CoordinateSpace k → E}
    (hf : MemLp f 2 (auxiliaryMeasure k)) (hB : MemLp B 2 (auxiliaryMeasure k)) :
    Integrable (fun p => f p • B p) (auxiliaryMeasure k) := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).1 hB
  refine Integrable.mono' ((h1.add h2).div_const 2)
    (hf.aestronglyMeasurable.smul hB.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_smul]
  have := two_mul_le_add_sq ‖f p‖ ‖B p‖
  simp only [Pi.add_apply]
  linarith

theorem synthesis_auxiliaryLift (hk : 0 < k) (j : ℤ)
    {B : Heis k × CoordinateSpace k → HorizontalSpace k} (hB : MemLp B 2 (auxiliaryMeasure k))
    (x : Heis k) :
    (auxiliaryField hk j).synthesis hk (auxiliaryLift hk hB) x =
      ∫ p, auxiliaryWeight j x p • B p ∂auxiliaryMeasure k := by
  have hint := integrable_smul_of_memLp (memLp_auxiliaryWeight hk j x) hB
  refine ext_inner_left ℝ fun e => ?_
  rw [OperatorField.synthesis_apply, ContinuousLinearMap.adjoint_inner_right, ← integral_inner hint]
  show inner ℝ (auxiliaryVector hk j x e) (auxiliaryLift hk hB) = _
  rw [auxiliaryVector, auxiliaryLift, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_auxiliaryVector hk j x e).coeFn_toLp,
    ((dualFrame hk).comp_memLp' hB).coeFn_toLp] with p h1 h2
  rw [h1, h2, Function.comp_apply, real_inner_smul_left, inner_layerVector_dualFrame,
    real_inner_smul_right]

instance sigmaFinite_volume_heis : SigmaFinite (volume : Measure (Heis k)) :=
  (coordMeasurableEquiv k).symm.sigmaFinite_map

theorem integral_auxiliaryMeasure {F : Heis k × CoordinateSpace k → ℝ}
    (hF : Integrable F (auxiliaryMeasure k)) :
    ∫ p, F p ∂auxiliaryMeasure k =
      ∫ z, ∫ w in Metric.closedBall (0 : CoordinateSpace k) 1, F (z, w) := by
  rw [auxiliaryMeasure] at hF ⊢
  exact integral_prod F hF

theorem integral_auxiliaryWeight_mul_density (hk : 0 < k) (j : ℤ) {g : Heis k → ℝ}
    (hg : ∀ z, ContDiff ℝ ∞ fun w => g (rescaledPoint (scale j) z w))
    (hD : MemLp (representationDensity (scale j) g) 2 (auxiliaryMeasure k)) (x : Heis k) :
    ∫ p, auxiliaryWeight j x p * representationDensity (scale j) g p ∂auxiliaryMeasure k =
      (scale j) ^ (k + 1) * (∫ u, bump k u ^ 2) / √(auxiliaryMass k) * g x := by
  have hr := scale_pos j
  have hint : Integrable (fun p => auxiliaryWeight j x p * representationDensity (scale j) g p)
      (auxiliaryMeasure k) := by
    have h := integrable_smul_of_memLp (memLp_auxiliaryWeight hk j x) hD
    simpa only [smul_eq_mul] using h
  rw [integral_auxiliaryMeasure hint]
  have h1 : ∀ z : Heis k, ∫ w in Metric.closedBall (0 : CoordinateSpace k) 1,
      auxiliaryWeight j x (z, w) * representationDensity (scale j) g (z, w) =
      (scale j)⁻¹ ^ (k + 1) / √(auxiliaryMass k) *
        (bump k (chart (scale j) x z) ^ 2 * g x) := by
    intro z
    rw [← integral_ramp_mul_density hr (hg z), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [auxiliaryWeight, auxiliaryProfile]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_mul_const,
    integral_comp_chart hr x (F := fun u => bump k u ^ 2)
      (continuous_bump.pow 2).aestronglyMeasurable]
  have hr0 : scale j ≠ 0 := hr.ne'
  have e : (scale j)⁻¹ ^ (k + 1) * scale j ^ (2 * k + 2) = scale j ^ (k + 1) := by
    rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_ne_zero _ hr0)]
    ring
  calc _ = ((scale j)⁻¹ ^ (k + 1) * scale j ^ (2 * k + 2)) * (∫ u, bump k u ^ 2) /
        √(auxiliaryMass k) * g x := by ring
    _ = _ := by rw [e]

end

end B0197
