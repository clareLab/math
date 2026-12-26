module

public import B0070.Normal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

namespace B0070

scoped notation "γ[" n "]" => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem map_inner_stdGaussian (v : E) :
    (stdGaussian E).map (fun x ↦ ⟪v, x⟫) = (gaussianReal 0 1).map (fun t ↦ ‖v‖ * t) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  have hc : (fun x ↦ ⟪v, x⟫) = ⇑(innerSL ℝ v) := by
    ext x
    simp
  rw [hc, h, gaussianReal_map_const_mul, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian, innerSL_apply_norm, mul_zero, mul_one,
    Real.toNNReal_of_nonneg (sq_nonneg _)]

theorem integral_comp_inner (v : E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} (hψ : StronglyMeasurable ψ) :
    ∫ x, ψ ⟪v, x⟫ ∂stdGaussian E = ∫ t, ψ (‖v‖ * t) ∂gaussianReal 0 1 := by
  have h1 : ∫ x, ψ ⟪v, x⟫ ∂stdGaussian E =
      ∫ y, ψ y ∂(stdGaussian E).map (fun x ↦ ⟪v, x⟫) :=
    (integral_map (by fun_prop) hψ.aestronglyMeasurable).symm
  have h2 : ∫ y, ψ y ∂(gaussianReal 0 1).map (fun t ↦ ‖v‖ * t) =
      ∫ t, ψ (‖v‖ * t) ∂gaussianReal 0 1 :=
    integral_map (by fun_prop) hψ.aestronglyMeasurable
  rw [h1, map_inner_stdGaussian, h2]

theorem stdGaussian_inner_preimage (v : E) {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian E {x | ⟪v, x⟫ ∈ s} = gaussianReal 0 1 {t | ‖v‖ * t ∈ s} := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ s) (map_inner_stdGaussian v)
  rwa [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs] at h

theorem stdGaussian_inner_eq {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    stdGaussian E {x | ⟪u, x⟫ = b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := stdGaussian_inner_preimage u (measurableSet_singleton b)
  simp only [mem_singleton_iff, hu, one_mul] at h
  rw [h, show {t : ℝ | t = b} = {b} from rfl, measure_singleton]

theorem stdGaussian_real_inner_Ici {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    (stdGaussian E).real {x | b ≤ ⟪u, x⟫} = 1 - normalCdf b := by
  have h := stdGaussian_inner_preimage u (measurableSet_Ici (a := b))
  simp only [mem_Ici, hu, one_mul] at h
  rw [measureReal_def, h, show {t : ℝ | b ≤ t} = Ici b from rfl, ← measureReal_def,
    gaussianReal_real_Ici]

theorem stdGaussian_map_neg : (stdGaussian E).map (fun x ↦ -x) = stdGaussian E := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  simpa using h

theorem integrable_inner_stdGaussian (v : E) : Integrable (fun x ↦ ⟪v, x⟫) (stdGaussian E) :=
  (innerSL ℝ v).integrable_comp IsGaussian.integrable_id

theorem integral_inner_stdGaussian (v : E) : ∫ x, ⟪v, x⟫ ∂stdGaussian E = 0 := by
  have h := integral_inner (𝕜 := ℝ) (μ := stdGaussian E) IsGaussian.integrable_id v
  simp only [id_eq] at h
  rw [h, integral_id_stdGaussian, inner_zero_right]

theorem memLp_inner_stdGaussian (v : E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun x ↦ ⟪v, x⟫) p (stdGaussian E) :=
  (innerSL ℝ v).comp_memLp' (IsGaussian.memLp_id _ p hp)

theorem integral_inner_mul_inner_stdGaussian (v w : E) :
    ∫ x, ⟪v, x⟫ * ⟪w, x⟫ ∂stdGaussian E = ⟪v, w⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) (IsGaussian.memLp_id _ 2 (by simp)) v w
  rw [covarianceBilin_stdGaussian] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  rw [← h]
  exact innerSL_apply_apply (𝕜 := ℝ) v w

theorem setIntegral_inner_Ici_inner {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    ∫ x in {x | b ≤ ⟪u, x⟫}, ⟪u, x⟫ ∂stdGaussian E = phi b := by
  have hm : MeasurableSet {x : E | b ≤ ⟪u, x⟫} := measurableSet_le measurable_const (by fun_prop)
  rw [← integral_indicator hm]
  have h := integral_comp_inner u (ψ := (Ici b).indicator id)
    ((stronglyMeasurable_id).indicator measurableSet_Ici)
  have heq : (fun x ↦ (Ici b).indicator id ⟪u, x⟫) =
      {x : E | b ≤ ⟪u, x⟫}.indicator (fun x ↦ ⟪u, x⟫) := by
    ext x
    by_cases hx : b ≤ ⟪u, x⟫ <;> simp [indicator, hx]
  rw [heq] at h
  rw [h, hu, integral_gaussianReal_eq]
  have he : (fun t ↦ phi t • (Ici b).indicator id (1 * t)) =
      (Ici b).indicator (fun t ↦ t * phi t) := by
    ext t
    by_cases ht : t ∈ Ici b <;> simp [ht, mul_comm]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_mul_phi]


theorem setIntegral_inner_Ici_id {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    ∫ x in {x | b ≤ ⟪u, x⟫}, x ∂stdGaussian E = phi b • u := by
  set H := {x : E | b ≤ ⟪u, x⟫}
  have hm : MeasurableSet H := measurableSet_le measurable_const (by fun_prop)
  set R := (ℝ ∙ u).reflection
  have hR : ∀ x, R x = (2 * ⟪u, x⟫) • u - x := by
    intro x
    rw [Submodule.reflection_apply, Submodule.starProjection_unit_singleton ℝ hu, two_smul,
      ← add_smul, two_mul]
  have hRH : ∀ x, R x ∈ H ↔ x ∈ H := by
    intro x
    simp only [H, Set.mem_ofPred_eq, hR, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq,
      hu]
    constructor <;> intro h <;> linarith
  set v := ∫ x in H, x ∂stdGaussian E
  have hv : R v = v := by
    have hmap := stdGaussian_map R
    have h1 : ∫ x, H.indicator id x ∂stdGaussian E =
        ∫ x, H.indicator id (R x) ∂stdGaussian E := by
      conv_lhs => rw [← hmap]
      exact integral_map R.continuous.measurable.aemeasurable
        (stronglyMeasurable_id.indicator hm).aestronglyMeasurable
    have h2 : (fun x ↦ H.indicator id (R x)) = fun x ↦ R (H.indicator id x) := by
      ext x
      by_cases hx : x ∈ H
      · simp [indicator, hx, (hRH x).2 hx]
      · simp [indicator, hx, mt (hRH x).1 hx]
    rw [h2] at h1
    have h3 : ∫ x, R (H.indicator id x) ∂stdGaussian E = R (∫ x, H.indicator id x ∂stdGaussian E) :=
      R.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (IsGaussian.integrable_id.indicator hm)
    rw [h3] at h1
    simp only [v, ← integral_indicator hm]
    exact h1.symm
  have hinner : ⟪u, v⟫ = phi b := by
    show ⟪u, ∫ x in H, x ∂stdGaussian E⟫ = phi b
    rw [← integral_inner (𝕜 := ℝ) (f := fun x ↦ x) (IsGaussian.integrable_id.integrableOn)]
    exact setIntegral_inner_Ici_inner hu b
  rw [hR, hinner] at hv
  have h2 : (2 : ℝ) • v = (2 * phi b) • u := by
    rw [two_smul]
    nth_rewrite 1 [← hv]
    abel
  calc v = (1 / 2 : ℝ) • ((2 : ℝ) • v) := by rw [smul_smul]; norm_num
    _ = phi b • u := by rw [h2, smul_smul]; congr 1; ring

end B0070
