module

public import B0142.Gaussian.Linear
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {m : ℕ}

theorem indicator_sub_one_mul_self (s : ℝ) :
    ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) s - 1) * s = |s| := by
  by_cases h : 0 < s
  · rw [Set.indicator_of_mem (show s ∈ Ioi 0 from h), abs_of_pos h]
    ring
  · rw [Set.indicator_of_notMem (show s ∉ Ioi 0 from h), abs_of_nonpos (not_lt.1 h)]
    ring

theorem abs_indicator_sub_one_le (s : ℝ) :
    |(Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) s - 1| ≤ 1 := by
  by_cases h : 0 < s
  · rw [Set.indicator_of_mem (show s ∈ Ioi 0 from h)]
    norm_num
  · rw [Set.indicator_of_notMem (show s ∉ Ioi 0 from h)]
    norm_num

theorem measurable_indicator_sub_one :
    Measurable fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) s - 1 :=
  (measurable_const.indicator measurableSet_Ioi).sub measurable_const

theorem integrable_inner_stdGaussian (e : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ξ ↦ ⟪e, ξ⟫) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
  (integrable_comp_inner_iff e (ψ := fun t ↦ t) stronglyMeasurable_id).2
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).const_mul ‖e‖)

theorem integral_inner_sq_stdGaussian (e : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, ⟪e, ξ⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = ‖e‖ ^ 2 := by
  rw [integral_comp_inner e (ψ := fun t ↦ t ^ 2) (continuous_pow 2).stronglyMeasurable]
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  rw [h, mul_one]

theorem integrable_inner_sq_stdGaussian (e : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ξ ↦ ⟪e, ξ⟫ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
  (integrable_comp_inner_iff e (ψ := fun t ↦ t ^ 2) (continuous_pow 2).stronglyMeasurable).2
    (by
      simp_rw [mul_pow]
      exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).const_mul _)

theorem integral_sign_inner_orthogonal {v e : EuclideanSpace ℝ (Fin m)} (hve : ⟪e, v⟫ = 0) :
    ∫ ξ, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪e, ξ⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = 0 := by
  set F : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun ξ ↦ ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪e, ξ⟫ with hF
  set R := (ℝ ∙ e)ᗮ.reflection
  have hv : v ∈ (ℝ ∙ e)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hve
  have hRv : R v = v := Submodule.reflection_mem_subspace_eq_self hv
  have hRe : R e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  have hsym : ∀ ξ, F (R ξ) = -F ξ := by
    intro ξ
    have h1 : ⟪v, R ξ⟫ = ⟪v, ξ⟫ := by
      rw [← LinearIsometryEquiv.inner_map_map R v (R ξ), hRv,
        Submodule.reflection_reflection]
    have h2 : ⟪e, R ξ⟫ = -⟪e, ξ⟫ := by
      rw [← LinearIsometryEquiv.inner_map_map R e (R ξ), hRe,
        Submodule.reflection_reflection, inner_neg_left]
    simp only [hF, h1, h2]
    ring
  have hFm : Measurable F :=
    (measurable_indicator_sub_one.comp (by fun_prop)).mul (by fun_prop)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin m))).map R =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := stdGaussian_map R
  have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin m))) R.continuous.aemeasurable
    hFm.aestronglyMeasurable
  rw [hmap] at h
  simp_rw [hsym, integral_neg] at h
  linarith

theorem integrable_sign_mul_inner (v u : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun ξ ↦ ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪u, ξ⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  refine (integrable_inner_stdGaussian u).norm.mono'
    ((measurable_indicator_sub_one.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  nlinarith [abs_indicator_sub_one_le ⟪v, ξ⟫, abs_nonneg ⟪u, ξ⟫]

theorem integral_sign_inner {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1)
    (e : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪e, ξ⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = (∫ t, |t| ∂gaussianReal 0 1) * ⟪v, e⟫ := by
  have hve : ⟪e - ⟪v, e⟫ • v, v⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, real_inner_comm]
    ring
  have e1 : (fun ξ ↦ ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪e, ξ⟫) =
      fun ξ ↦ ⟪v, e⟫ * |⟪v, ξ⟫| +
        ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪v, ξ⟫ - 1) * ⟪e - ⟪v, e⟫ • v, ξ⟫ := by
    funext ξ
    rw [← indicator_sub_one_mul_self ⟪v, ξ⟫, inner_sub_left, real_inner_smul_left]
    ring
  have hab : Integrable (fun ξ ↦ ⟪v, e⟫ * |⟪v, ξ⟫|) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (integrable_inner_stdGaussian v).abs.const_mul _
  rw [e1, integral_add hab (integrable_sign_mul_inner v _), integral_const_mul,
    integral_sign_inner_orthogonal hve, add_zero,
    integral_comp_inner v (ψ := fun t ↦ |t|) continuous_abs.stronglyMeasurable, hv]
  simp only [one_mul]
  ring

end B0142
