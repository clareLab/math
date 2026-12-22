module

public import B0049.Cone.Epigraph
public import B0049.Gaussian.Radial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hC : ∀ y, |f' y| ≤ C) (a b : ℝ) : |f a - f b| ≤ C * |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hf y).hasDerivWithinAt) (fun y _ ↦ by rw [Real.norm_eq_abs]; exact hC y)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using h

theorem abs_mul_phi_le (y : ℝ) : |y * phi y| ≤ phi 0 := by
  have h1 : |y| ≤ exp (y ^ 2 / 2) := by
    nlinarith [add_one_le_exp (y ^ 2 / 2), sq_abs y, sq_nonneg (|y| - 1)]
  have h2 : |y| * exp (-y ^ 2 / 2) ≤ 1 := by
    calc |y| * exp (-y ^ 2 / 2) ≤ exp (y ^ 2 / 2) * exp (-y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add, show y ^ 2 / 2 + -y ^ 2 / 2 = 0 by ring, exp_zero]
  have h3 : 0 ≤ (√(2 * π))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg (phi_nonneg y)]
  simp only [phi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one]
  calc |y| * ((√(2 * π))⁻¹ * exp (-y ^ 2 / 2)) = (√(2 * π))⁻¹ * (|y| * exp (-y ^ 2 / 2)) := by
        ring
    _ ≤ (√(2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = (√(2 * π))⁻¹ := mul_one _

theorem abs_phi_sub_le (a b : ℝ) : |phi a - phi b| ≤ phi 0 * |a - b| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_phi (fun y ↦ by rw [abs_neg]; exact abs_mul_phi_le y) a b

theorem abs_tail_sub_le (a b : ℝ) : |tail a - tail b| ≤ phi 0 * |a - b| :=
  abs_sub_le_of_hasDerivAt hasDerivAt_tail
    (fun y ↦ by rw [abs_neg, abs_of_nonneg (phi_nonneg y)]; exact phi_le y) a b

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def arcsinDeficit (K : Set E) : ℝ := arcsin ‖scaledFirstMoment K‖ - π * gaussianMass K

noncomputable def momentDerivative {n : E} {N : ℕ} (a : Fin N → (ℝ ∙ n)ᗮ)
    (j : Fin N) (w : (ℝ ∙ n)ᗮ) (x : (ℝ ∙ n)ᗮ) : E :=
  (-(supportFun a x * phi (supportFun a x)) *
      (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) x) • n +
    (-phi (supportFun a x) * (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) x) • (x : E)

theorem integrable_bound_variation {n : E} (w : (ℝ ∙ n)ᗮ) :
    Integrable (fun x : (ℝ ∙ n)ᗮ ↦ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|)) (stdGaussian (ℝ ∙ n)ᗮ) := by
  have hx : Integrable (fun x : (ℝ ∙ n)ᗮ ↦ ‖x‖) (stdGaussian (ℝ ∙ n)ᗮ) :=
    (IsGaussian.integrable_id (μ := stdGaussian (ℝ ∙ n)ᗮ)).norm
  have hx2 : Integrable (fun x : (ℝ ∙ n)ᗮ ↦ ‖x‖ ^ 2) (stdGaussian (ℝ ∙ n)ᗮ) :=
    integrable_norm_sq_stdGaussian
  refine (((hx.const_mul ‖w‖).add (hx2.const_mul ‖w‖)).const_mul (phi 0)).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  have h1 : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
  have h0 := phi_nonneg 0
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  refine mul_le_mul_of_nonneg_left ?_ h0
  nlinarith [norm_nonneg x, norm_nonneg w, abs_nonneg ⟪w, x⟫]

theorem hasDerivAt_scaledFirstMoment_perturbPoint {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) (j : Fin N) (w : (ℝ ∙ n)ᗮ) :
    Integrable (momentDerivative a j w) (stdGaussian (ℝ ∙ n)ᗮ) ∧
      HasDerivAt (fun s ↦ scaledFirstMoment (epigraphCone n (perturbPoint a (a j) w s)))
        (√(2 * π) • ∫ x, momentDerivative a j w x ∂stdGaussian (ℝ ∙ n)ᗮ) 0 := by
  have hh := continuous_supportFun a
  have hind : Measurable ((normalCone a (a j)).indicator fun x ↦ ⟪w, x⟫) :=
    (continuous_const.inner continuous_id).measurable.indicator
      (isClosed_normalCone a (a j)).measurableSet
  have hF'm : AEStronglyMeasurable (momentDerivative a j w) (stdGaussian (ℝ ∙ n)ᗮ) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold momentDerivative
    exact ((((hh.mul (continuous_phi.comp hh)).neg.measurable.mul hind).smul_const n).add
      (((continuous_phi.comp hh).neg.measurable.mul hind).smul
        continuous_subtype_val.measurable))
  have hlip : ∀ x : (ℝ ∙ n)ᗮ, LipschitzOnWith (Real.nnabs (phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|)))
      (fun s ↦ phi (supportFun (perturbPoint a (a j) w s) x) • n +
        tail (supportFun (perturbPoint a (a j) w s) x) • (x : E)) univ := by
    intro x
    refine LipschitzOnWith.of_dist_le_mul fun s _ s' _ ↦ ?_
    set h₁ := supportFun (perturbPoint a (a j) w s) x
    set h₂ := supportFun (perturbPoint a (a j) w s') x
    have hΔ : |h₁ - h₂| ≤ |s - s'| * |⟪w, x⟫| := abs_supportFun_perturbPoint_sub a (a j) w s s' x
    have hb0 : 0 ≤ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|) := by positivity [phi_nonneg 0]
    rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hb0]
    have e : phi h₁ • n + tail h₁ • (x : E) - (phi h₂ • n + tail h₂ • (x : E)) =
        (phi h₁ - phi h₂) • n + (tail h₁ - tail h₂) • (x : E) := by
      rw [sub_smul, sub_smul]
      abel
    rw [e]
    calc ‖(phi h₁ - phi h₂) • n + (tail h₁ - tail h₂) • (x : E)‖
        ≤ ‖(phi h₁ - phi h₂) • n‖ + ‖(tail h₁ - tail h₂) • (x : E)‖ := norm_add_le _ _
      _ = |phi h₁ - phi h₂| * 1 + |tail h₁ - tail h₂| * ‖x‖ := by
          rw [norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs, Submodule.norm_coe]
      _ ≤ phi 0 * |h₁ - h₂| * 1 + phi 0 * |h₁ - h₂| * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_phi_sub_le _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (abs_tail_sub_le _ _) (norm_nonneg _))
      _ ≤ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|) * |s - s'| := by
          have h0 := phi_nonneg 0
          have := mul_le_mul_of_nonneg_left hΔ
            (mul_nonneg h0 (add_nonneg zero_le_one (norm_nonneg x)))
          nlinarith [this]
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := stdGaussian (ℝ ∙ n)ᗮ)
    (F := fun s x ↦ phi (supportFun (perturbPoint a (a j) w s) x) • n +
      tail (supportFun (perturbPoint a (a j) w s) x) • (x : E))
    (F' := momentDerivative a j w) (x₀ := 0)
    (bound := fun x ↦ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|)) univ_mem
    (Eventually.of_forall fun s ↦
      (((continuous_phi.comp (continuous_supportFun _)).smul continuous_const).add
        ((continuous_tail.comp (continuous_supportFun _)).smul
          continuous_subtype_val)).aestronglyMeasurable)
    (integrable_epigraphCone_integrand _) hF'm (ae_of_all _ hlip)
    (integrable_bound_variation w)
    (by
      filter_upwards [ae_inner_ne_of_ne a] with x hx
      exact ((hasDerivAt_comp_supportFun_perturbPoint hasDerivAt_phi ⟨j, rfl⟩ w x
        hx).smul_const n).add ((hasDerivAt_comp_supportFun_perturbPoint hasDerivAt_tail
          ⟨j, rfl⟩ w x hx).smul_const (x : E)))
  refine ⟨hd.1, ?_⟩
  have e : (fun s ↦ scaledFirstMoment (epigraphCone n (perturbPoint a (a j) w s))) = fun s ↦
      √(2 * π) • ∫ x, (phi (supportFun (perturbPoint a (a j) w s) x) • n +
        tail (supportFun (perturbPoint a (a j) w s) x) • (x : E)) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    ext1 s
    exact scaledFirstMoment_epigraphCone hn _
  rw [e]
  exact hd.2.const_smul (√(2 * π))

theorem hasDerivAt_gaussianMass_perturbPoint {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) (j : Fin N) (w : (ℝ ∙ n)ᗮ) :
    Integrable (fun x ↦ -phi (supportFun a x) * (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) x)
        (stdGaussian (ℝ ∙ n)ᗮ) ∧
      HasDerivAt (fun s ↦ gaussianMass (epigraphCone n (perturbPoint a (a j) w s)))
        (∫ x, -phi (supportFun a x) * (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) x
          ∂stdGaussian (ℝ ∙ n)ᗮ) 0 := by
  have hh := continuous_supportFun a
  have hind : Measurable ((normalCone a (a j)).indicator fun x ↦ ⟪w, x⟫) :=
    (continuous_const.inner continuous_id).measurable.indicator
      (isClosed_normalCone a (a j)).measurableSet
  have hlip : ∀ x : (ℝ ∙ n)ᗮ, LipschitzOnWith (Real.nnabs (phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|)))
      (fun s ↦ tail (supportFun (perturbPoint a (a j) w s) x)) univ := by
    intro x
    refine LipschitzOnWith.of_dist_le_mul fun s _ s' _ ↦ ?_
    have hΔ := abs_supportFun_perturbPoint_sub a (a j) w s s' x
    have hb0 : 0 ≤ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|) := by positivity [phi_nonneg 0]
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hb0]
    have h0 := phi_nonneg 0
    have h1 := abs_tail_sub_le (supportFun (perturbPoint a (a j) w s) x)
      (supportFun (perturbPoint a (a j) w s') x)
    have h2 := mul_le_mul_of_nonneg_left hΔ h0
    have h3 : 0 ≤ ‖x‖ * |⟪w, x⟫| * |s - s'| :=
      mul_nonneg (mul_nonneg (norm_nonneg x) (abs_nonneg _)) (abs_nonneg _)
    nlinarith [mul_nonneg h0 h3]
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := stdGaussian (ℝ ∙ n)ᗮ)
    (F := fun s x ↦ tail (supportFun (perturbPoint a (a j) w s) x))
    (F' := fun x ↦ -phi (supportFun a x) * (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) x)
    (x₀ := 0) (bound := fun x ↦ phi 0 * ((1 + ‖x‖) * |⟪w, x⟫|)) univ_mem
    (Eventually.of_forall fun s ↦
      (continuous_tail.comp (continuous_supportFun _)).aestronglyMeasurable)
    (Integrable.of_bound (continuous_tail.comp (continuous_supportFun _)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (tail_nonneg _)]
        exact tail_le_one _))
    ((continuous_phi.comp hh).neg.measurable.mul hind).aestronglyMeasurable
    (ae_of_all _ hlip) (integrable_bound_variation w)
    (by
      filter_upwards [ae_inner_ne_of_ne a] with x hx
      exact hasDerivAt_comp_supportFun_perturbPoint hasDerivAt_tail ⟨j, rfl⟩ w x hx)
  refine ⟨hd.1, ?_⟩
  have e : (fun s ↦ gaussianMass (epigraphCone n (perturbPoint a (a j) w s))) = fun s ↦
      ∫ x, tail (supportFun (perturbPoint a (a j) w s) x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    ext1 s
    exact gaussianMass_epigraphCone hn _
  rw [e]
  exact hd.2

end B0049
