module

public import B0121.Statements.Main
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real WithLp
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem stdGaussian_map_of_adjoint (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) : (stdGaussian E).map T = stdGaussian V := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map T.measurable.aemeasurable (by fun_prop)]
  simp_rw [hTS]
  rw [← charFun_apply, charFun_stdGaussian, S.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem inner_toLp_prod (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E) (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫)
    (n g : E) (t : WithLp 2 (V × ℝ)) :
    ⟪toLp 2 (T g, ⟪n, g⟫), t⟫ = ⟪g, S (ofLp t).1 + (ofLp t).2 • n⟫ := by
  rw [prod_inner_apply, ofLp_toLp, inner_add_right, real_inner_smul_right, hTS,
    real_inner_comm n g]
  simp only [RCLike.inner_apply, conj_trivial]

theorem stdGaussian_map_prod_of_adjoint (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) {n : E} (hn : ‖n‖ = 1) (hnS : ∀ t, ⟪n, S t⟫ = 0) :
    (stdGaussian E).map (fun g ↦ (T g, ⟪n, g⟫)) = (stdGaussian V).prod (gaussianReal 0 1) := by
  have hm : Measurable fun g : E ↦ (T g, ⟪n, g⟫) := by fun_prop
  refine charFun_eq_prod_iff.1 fun t ↦ ?_
  rw [charFun_apply, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
    integral_map hm.aemeasurable (by fun_prop)]
  simp only [MeasurableEquiv.coe_toLp]
  simp_rw [inner_toLp_prod T S hTS n]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have h1 : ‖S (ofLp t).1 + (ofLp t).2 • n‖ ^ 2 = ‖(ofLp t).1‖ ^ 2 + (ofLp t).2 ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, hnS, S.norm_map, norm_smul,
      hn, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h2 : ((‖S (ofLp t).1 + (ofLp t).2 • n‖ : ℝ) : ℂ) ^ 2 =
      ((‖(ofLp t).1‖ : ℝ) : ℂ) ^ 2 + (((ofLp t).2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub]
  linear_combination (-1 / 2 : ℂ) * h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem inner_sub_adjoint_eq_zero (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) (D : E) (t : V) : ⟪D - S (T D), S t⟫ = 0 := by
  rw [inner_sub_left, S.inner_map_map, ← hTS]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem inner_eq_adjoint_add (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) (D g : E) :
    ⟪D, g⟫ = ⟪T D, T g⟫ + ⟪D - S (T D), g⟫ := by
  rw [inner_sub_left, real_inner_comm g (S (T D)), ← hTS, real_inner_comm (T g) (T D)]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem norm_sq_sub_adjoint_add (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) (D : E) :
    ‖D - S (T D)‖ ^ 2 + ‖T D‖ ^ 2 = ‖D‖ ^ 2 := by
  have h := norm_add_sq_real (D - S (T D)) (S (T D))
  rw [sub_add_cancel, inner_sub_adjoint_eq_zero T S hTS, S.norm_map] at h
  linarith

theorem integral_max_inner_sub_of_adjoint (T : E →L[ℝ] V) (S : V →ₗᵢ[ℝ] E)
    (hTS : ∀ g t, ⟪T g, t⟫ = ⟪g, S t⟫) (D : E) {F : V → ℝ} (hF : Continuous F) :
    ∫ g, max (⟪D, g⟫ - F (T g)) 0 ∂stdGaussian E =
      ∫ q, max (‖D - S (T D)‖ * q.2 + ⟪T D, q.1⟫ - F q.1) 0
        ∂(stdGaussian V).prod (gaussianReal 0 1) := by
  set w := D - S (T D) with hw_def
  by_cases hw : w = 0
  · have e : ∀ g, max (⟪D, g⟫ - F (T g)) 0 = max (⟪T D, T g⟫ - F (T g)) 0 := by
      intro g
      rw [inner_eq_adjoint_add T S hTS D g, ← hw_def, hw, inner_zero_left, add_zero]
    simp_rw [e, hw, norm_zero, zero_mul, zero_add]
    have h := integral_fun_fst (μ := stdGaussian V) (ν := gaussianReal 0 1)
      (fun u : V ↦ max (⟪T D, u⟫ - F u) 0)
    rw [h, ← stdGaussian_map_of_adjoint T S hTS,
      integral_map T.measurable.aemeasurable (by fun_prop)]
    simp
  · have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set n := ‖w‖⁻¹ • w with hn_def
    have hn : ‖n‖ = 1 := by
      rw [hn_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    have hnS : ∀ t, ⟪n, S t⟫ = 0 := by
      intro t
      rw [hn_def, real_inner_smul_left, hw_def, inner_sub_adjoint_eq_zero T S hTS, mul_zero]
    have hwn : ∀ g, ⟪w, g⟫ = ‖w‖ * ⟪n, g⟫ := by
      intro g
      rw [hn_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
    rw [← stdGaussian_map_prod_of_adjoint T S hTS hn hnS,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp only
    rw [inner_eq_adjoint_add T S hTS D g, ← hw_def, hwn]
    congr 1
    ring

end B0121
