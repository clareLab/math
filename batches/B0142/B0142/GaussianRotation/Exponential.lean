module

public import B0142.Model.Density
public import B0142.Recovery.Signs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

theorem map_add_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (x + ·) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y ↦ ENNReal.ofReal (likelihoodRatio x y)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_const_add x) hs, withDensity_apply _ hs,
    ← lintegral_indicator_one (measurable_const_add x hs), ← lintegral_indicator hs]
  have h := lintegral_stdGaussian_comp_add x (h := s.indicator 1) (measurable_one.indicator hs)
  convert h using 1
  · refine lintegral_congr fun z ↦ ?_
    by_cases hz : x + z ∈ s
    · rw [Set.indicator_of_mem (show z ∈ (x + ·) ⁻¹' s from hz), Set.indicator_of_mem hz]
      rfl
    · rw [Set.indicator_of_notMem (show z ∉ (x + ·) ⁻¹' s from hz), Set.indicator_of_notMem hz]
  · refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

theorem integral_comp_add_stdGaussian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → F} (hg : StronglyMeasurable g) :
    ∫ z, g (x + z) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ y, likelihoodRatio x y • g y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm : Measurable fun y ↦ ENNReal.ofReal (likelihoodRatio x y) :=
    (measurable_likelihoodRatio.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← integral_map (measurable_const_add x).aemeasurable hg.aestronglyMeasurable,
    map_add_stdGaussian, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (likelihoodRatio_pos x y).le]

theorem exp_inner_eq_mul_likelihoodRatio (t y : EuclideanSpace ℝ (Fin d)) :
    exp ⟪t, y⟫ = exp (‖t‖ ^ 2 / 2) * likelihoodRatio t y := by
  unfold likelihoodRatio
  rw [← exp_add]
  ring_nf

theorem integral_exp_inner_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → F} (hg : StronglyMeasurable g) :
    ∫ y, exp ⟪t, y⟫ • g y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      exp (‖t‖ ^ 2 / 2) • ∫ z, g (t + z) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [integral_comp_add_stdGaussian t hg, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [smul_smul, exp_inner_eq_mul_likelihoodRatio]

theorem integrable_exp_inner (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ exp ⟪t, y⟫) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := (integrable_likelihoodRatio t).const_mul (exp (‖t‖ ^ 2 / 2))
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [exp_inner_eq_mul_likelihoodRatio]

theorem integral_exp_inner (t : EuclideanSpace ℝ (Fin d)) :
    ∫ y, exp ⟪t, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = exp (‖t‖ ^ 2 / 2) := by
  have h := integral_exp_inner_smul t (g := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h

theorem exp_inner_sq (t y : EuclideanSpace ℝ (Fin d)) :
    exp ⟪t, y⟫ ^ 2 = exp ⟪(2 : ℝ) • t, y⟫ := by
  rw [sq, ← exp_add, real_inner_smul_left]
  ring_nf

theorem memLp_exp_inner (t : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y ↦ exp ⟪t, y⟫) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine (integrable_exp_inner ((2 : ℝ) • t)).congr (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [exp_inner_sq]

theorem memLp_inner_stdGaussian (b : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y ↦ ⟪b, y⟫) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_inner_sq_stdGaussian b)

theorem integral_inner_stdGaussian (b : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪b, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian
    (EuclideanSpace ℝ (Fin d)))) b
  simp only [id] at h
  rw [h, integral_id_stdGaussian, inner_zero_right]

theorem integral_exp_inner_mul_inner (t b : EuclideanSpace ℝ (Fin d)) :
    ∫ y, exp ⟪t, y⟫ * ⟪b, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      exp (‖t‖ ^ 2 / 2) * ⟪b, t⟫ := by
  have h := integral_exp_inner_smul t (g := fun y ↦ ⟪b, y⟫)
    (continuous_const.inner continuous_id).stronglyMeasurable
  simp only [smul_eq_mul] at h
  rw [h]
  congr 1
  simp_rw [inner_add_right]
  rw [integral_add (integrable_const _) (integrable_inner_stdGaussian b), integral_const,
    probReal_univ, one_smul, integral_inner_stdGaussian, add_zero]

theorem integral_exp_inner_mul_exp_inner (t s : EuclideanSpace ℝ (Fin d)) :
    ∫ y, exp ⟪t, y⟫ * exp ⟪s, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      exp (‖t + s‖ ^ 2 / 2) := by
  rw [← integral_exp_inner (t + s)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [← exp_add, inner_add_left]

theorem integral_exp_inner_prod (v w : EuclideanSpace ℝ (Fin d)) :
    ∫ p, exp (⟪v, p.1⟫ + ⟪w, p.2⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))) = exp (‖v‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2) := by
  simp_rw [exp_add]
  rw [integral_prod_mul (fun x ↦ exp ⟪v, x⟫) (fun x ↦ exp ⟪w, x⟫), integral_exp_inner,
    integral_exp_inner]

theorem integral_exp_inner_prod_prod (v w u : EuclideanSpace ℝ (Fin d)) :
    ∫ p, exp (⟪v, p.1⟫ + ⟪w, p.2.1⟫ + ⟪u, p.2.2⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      exp (‖v‖ ^ 2 / 2 + ‖w‖ ^ 2 / 2 + ‖u‖ ^ 2 / 2) := by
  have h : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d), exp (⟪v, p.1⟫ + ⟪w, p.2.1⟫ + ⟪u, p.2.2⟫) =
      exp ⟪v, p.1⟫ * exp (⟪w, p.2.1⟫ + ⟪u, p.2.2⟫) := fun p ↦ by
    rw [← exp_add, add_assoc]
  simp_rw [h]
  rw [integral_prod_mul (fun x ↦ exp ⟪v, x⟫)
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ exp (⟪w, q.1⟫ + ⟪u, q.2⟫)),
    integral_exp_inner, integral_exp_inner_prod, ← exp_add, add_assoc]

end B0142
