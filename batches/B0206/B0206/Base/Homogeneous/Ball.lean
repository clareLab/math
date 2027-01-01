module

public import B0206.Base.Homogeneous.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace B0206.Base

namespace HomogeneousGroup

open MeasureTheory Set Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} [HomogeneousGroup E m]

variable (E) in
def homogeneousBall (R : ℝ) : Set E :=
  {x | distance 0 x ≤ R}

theorem mem_homogeneousBall {R : ℝ} {x : E} : x ∈ homogeneousBall E R ↔ distance 0 x ≤ R :=
  Iff.rfl

theorem continuous_distance_zero : Continuous fun x : E => distance 0 x :=
  continuous_distance.comp (continuous_const.prodMk continuous_id)

theorem distance_nonneg (x y : E) : 0 ≤ distance x y := by
  have h := distance_triangle x y x
  rw [distance_self, distance_comm y x] at h
  linarith

theorem isClosed_homogeneousBall (R : ℝ) : IsClosed (homogeneousBall E R) :=
  isClosed_le continuous_distance_zero continuous_const

theorem measurableSet_homogeneousBall (R : ℝ) : MeasurableSet (homogeneousBall E R) :=
  (isClosed_homogeneousBall R).measurableSet

theorem distance_zero_dilation {r : ℝ} (hr : 0 < r) (x : E) :
    distance 0 (dilation r x) = r * distance 0 x := by
  have h := distance_dilation r hr 0 x
  rwa [map_zero] at h

theorem dilation_dilation_inv {r : ℝ} (hr : r ≠ 0) (x : E) : dilation r (dilation r⁻¹ x) = x := by
  rw [dilation_dilation, mul_inv_cancel₀ hr, dilation_one]

theorem dilation_image_homogeneousBall {r : ℝ} (hr : 0 < r) (R : ℝ) :
    dilation r '' homogeneousBall E R = homogeneousBall E (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_homogeneousBall, distance_zero_dilation hr]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · intro hy
    refine ⟨dilation r⁻¹ y, ?_, dilation_dilation_inv hr.ne' y⟩
    rw [mem_homogeneousBall, distance_zero_dilation (inv_pos.2 hr), inv_mul_le_iff₀ hr]
    exact hy

theorem isBounded_homogeneousBall {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (homogeneousBall E R) := by
  have h := (dilation (E := E) R).lipschitzWith.isBounded_image (isBounded_distance_le (E := E))
  have e : homogeneousBall E R = dilation R '' {x : E | distance 0 x ≤ 1} := by
    have := dilation_image_homogeneousBall (E := E) hR 1
    rw [mul_one] at this
    exact this.symm
  rw [e]
  exact h

theorem isCompact_homogeneousBall {R : ℝ} (hR : 0 < R) : IsCompact (homogeneousBall E R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_homogeneousBall R) (isBounded_homogeneousBall hR)

theorem groupMul_mem_homogeneousBall {R S : ℝ} {x h : E} (hx : x ∈ homogeneousBall E R)
    (hh : distance 0 h ≤ S) : groupMul x h ∈ homogeneousBall E (R + S) := by
  rw [mem_homogeneousBall]
  calc distance 0 (groupMul x h) ≤ distance 0 x + distance x (groupMul x h) :=
        distance_triangle _ _ _
    _ = distance 0 x + distance 0 h := by
        rw [← distance_groupMul_left x 0 h, groupMul_zero]
    _ ≤ R + S := add_le_add hx hh

theorem distance_zero_horizontal_smul_le (v : EuclideanSpace ℝ (Fin m)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : distance 0 (horizontal (τ • v) : E) ≤ ‖v‖ := by
  refine (distance_horizontal_le _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hτ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hτ.2

theorem volume_homogeneousBall_dilation {r : ℝ} (hr : 0 < r) (R : ℝ) :
    volume (homogeneousBall E (r * R)) =
      ENNReal.ofReal |(dilation (E := E) r).det| * volume (homogeneousBall E R) := by
  rw [← dilation_image_homogeneousBall hr, Measure.addHaar_image_continuousLinearMap]

theorem volume_real_homogeneousBall_dilation {r : ℝ} (hr : 0 < r) (R : ℝ) :
    volume.real (homogeneousBall E (r * R)) =
      |(dilation (E := E) r).det| * volume.real (homogeneousBall E R) := by
  rw [measureReal_def, measureReal_def, volume_homogeneousBall_dilation hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem volume_real_homogeneousBall_pos {R : ℝ} (hR : 0 < R) :
    0 < volume.real (homogeneousBall E R) := by
  have hopen : IsOpen {x : E | distance 0 x < R} :=
    isOpen_lt continuous_distance_zero continuous_const
  have hpos : 0 < volume {x : E | distance 0 x < R} :=
    hopen.measure_pos volume ⟨0, by show distance (0 : E) 0 < R; rw [distance_self]; exact hR⟩
  have hle : volume {x : E | distance 0 x < R} ≤ volume (homogeneousBall E R) :=
    measure_mono fun x (hx : distance 0 x < R) => mem_homogeneousBall.2 hx.le
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne'
    (isCompact_homogeneousBall hR).measure_lt_top.ne

theorem setIntegral_comp_groupMul_le {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S) {h : E} (hh : distance 0 h ≤ S) :
    ∫ x in homogeneousBall E R, f (groupMul x h) ≤ ∫ y in homogeneousBall E (R + S), f y := by
  rw [← integral_indicator (measurableSet_homogeneousBall _),
    ← integral_indicator (measurableSet_homogeneousBall _)]
  have e := integral_groupMul_right h
    (fun y => (homogeneousBall E R).indicator (fun x => f (groupMul x h)) (groupMul y (-h)))
  simp only [groupMul_groupMul_neg] at e
  rw [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
    ((integrable_indicator_iff (measurableSet_homogeneousBall _)).2
      (hf.continuousOn.integrableOn_compact (isCompact_homogeneousBall (by linarith))))
    (Filter.Eventually.of_forall fun y => ?_)
  · exact indicator_nonneg (fun x _ => hf0 _) _
  · dsimp only
    by_cases hy : groupMul y (-h) ∈ homogeneousBall E R
    · have hy' : y ∈ homogeneousBall E (R + S) := by
        have := groupMul_mem_homogeneousBall hy hh
        rwa [groupMul_neg_groupMul] at this
      simp only [indicator_of_mem hy, indicator_of_mem hy', groupMul_neg_groupMul, le_refl]
    · rw [indicator_of_notMem hy]
      exact indicator_nonneg (fun x _ => hf0 _) _

theorem continuous_intervalIntegral_comp {f : E → ℝ} (hf : Continuous f) {p : ℝ → E}
    (hp : Continuous p) : Continuous fun x => ∫ τ in (0 : ℝ)..1, f (groupMul x (p τ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x τ => f (groupMul x (p τ)))
    (hf.comp (continuous_groupMul.comp (continuous_fst.prodMk (hp.comp continuous_snd)))) 0 1

theorem setIntegral_intervalIntegral_le {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    {p : ℝ → E} (hp : Continuous p) {R S : ℝ} (hR : 0 < R) (hS : 0 ≤ S)
    (hpS : ∀ τ ∈ Icc (0 : ℝ) 1, distance 0 (p τ) ≤ S) :
    ∫ x in homogeneousBall E R, (∫ τ in (0 : ℝ)..1, f (groupMul x (p τ))) ≤
      ∫ y in homogeneousBall E (R + S), f y := by
  have hc : Continuous (uncurry fun (τ : ℝ) (x : E) => f (groupMul x (p τ))) :=
    hf.comp (continuous_groupMul.comp (continuous_snd.prodMk (hp.comp continuous_fst)))
  have hint : Integrable (uncurry fun (τ : ℝ) (x : E) => f (groupMul x (p τ)))
      ((volume.restrict (uIoc 0 1)).prod (volume.restrict (homogeneousBall E R))) := by
    rw [Measure.prod_restrict]
    refine (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_homogeneousBall hR))).mono_set ?_
    exact prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) subset_rfl
  rw [← intervalIntegral_integral_swap hint]
  calc (∫ τ in (0 : ℝ)..1, ∫ x in homogeneousBall E R, f (groupMul x (p τ))) ≤
        ∫ τ in (0 : ℝ)..1, ∫ y in homogeneousBall E (R + S), f y := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun τ hτ => setIntegral_comp_groupMul_le hf hf0 hR hS (hpS τ hτ)
        have hi := hint.integral_prod_left
        rw [uIoc_of_le zero_le_one] at hi
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
    _ = ∫ y in homogeneousBall E (R + S), f y := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]

end HomogeneousGroup

end B0206.Base
