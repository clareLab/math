module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import B0049.OneDim.Sector

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem gaussianReal_real_Ici (c : ℝ) : (gaussianReal 0 1).real (Set.Ici c) = tail c := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_def, ← Ioi_ae_eq_Ici.measure_eq, ← measureReal_def, gaussianReal_real_Ioi, tail]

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

theorem integrable_comp_inner_iff (v : E) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → F} (hψ : StronglyMeasurable ψ) :
    Integrable (fun x ↦ ψ ⟪v, x⟫) (stdGaussian E) ↔
      Integrable (fun t ↦ ψ (‖v‖ * t)) (gaussianReal 0 1) := by
  have h1 := integrable_map_measure (μ := stdGaussian E) (f := fun x ↦ ⟪v, x⟫)
    hψ.aestronglyMeasurable (by fun_prop)
  have h2 := integrable_map_measure (μ := gaussianReal 0 1) (f := fun t ↦ ‖v‖ * t)
    hψ.aestronglyMeasurable (by fun_prop)
  rw [map_inner_stdGaussian] at h1
  exact h1.symm.trans h2

theorem stdGaussian_inner_preimage (v : E) {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian E {x | ⟪v, x⟫ ∈ s} = gaussianReal 0 1 {t | ‖v‖ * t ∈ s} := by
  have h := congrArg (fun μ : Measure ℝ ↦ μ s) (map_inner_stdGaussian v)
  rwa [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs] at h

theorem stdGaussian_inner_eq_zero {v : E} (hv : v ≠ 0) :
    stdGaussian E {x | ⟪v, x⟫ = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := stdGaussian_inner_preimage v (measurableSet_singleton (0 : ℝ))
  have hset : {t : ℝ | ‖v‖ * t ∈ ({0} : Set ℝ)} = {0} := by
    ext t
    simp [norm_ne_zero_iff.mpr hv]
  simp only [Set.mem_singleton_iff] at h hset
  rw [h, hset, measure_singleton]

theorem ae_inner_ne_zero {ι : Type*} [Countable ι] {v : ι → E} (hv : ∀ j, v j ≠ 0) :
    ∀ᵐ x ∂stdGaussian E, ∀ j, ⟪v j, x⟫ ≠ 0 :=
  ae_all_iff.2 fun j ↦ measure_eq_zero_iff_ae_notMem.1 (stdGaussian_inner_eq_zero (hv j))

theorem stdGaussian_halfSpace {v : E} (hv : v ≠ 0) :
    stdGaussian E {x | 0 ≤ ⟪v, x⟫} = 1 / 2 := by
  have h := stdGaussian_inner_preimage v (measurableSet_Ici (a := (0 : ℝ)))
  have hset : {t : ℝ | ‖v‖ * t ∈ Set.Ici 0} = Set.Ici 0 := by
    ext t
    simp [mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr hv)]
  simp only [Set.mem_Ici] at h hset
  rw [h, hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    gaussianReal_real_Ici, tail_zero, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

theorem stdGaussian_map_neg : (stdGaussian E).map (fun x ↦ -x) = stdGaussian E := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  simpa using h

end B0049
