module

public import B0049.Cone.Variation
public import B0049.OneDim.Constants

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_normalCone_first_order {n : E} (hn : ‖n‖ = 1) {N : ℕ} [NeZero N]
    (a : Fin N → (ℝ ∙ n)ᗮ) (j : Fin N) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hb : scaledFirstMoment (epigraphCone n a) = m • n)
    (hmin : ∀ (w : (ℝ ∙ n)ᗮ) (s : ℝ), arcsinDeficit (epigraphCone n a) ≤
      arcsinDeficit (epigraphCone n (perturbPoint a (a j) w s))) (w : (ℝ ∙ n)ᗮ) :
    ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0 := by
  obtain ⟨hint, hb'⟩ := hasDerivAt_scaledFirstMoment_perturbPoint hn a j w
  obtain ⟨hint0, hp'⟩ := hasDerivAt_gaussianMass_perturbPoint hn a j w
  set ind := (normalCone a (a j)).indicator (fun x ↦ ⟪w, x⟫) with hind
  set B' := √(2 * π) • ∫ x, momentDerivative a j w x ∂stdGaussian (ℝ ∙ n)ᗮ with hB'
  set b : ℝ → E := fun s ↦ scaledFirstMoment (epigraphCone n (perturbPoint a (a j) w s)) with hbdef
  have hb0 : b 0 = m • n := by
    simp only [hbdef, perturbPoint_zero, hb]
  have hnorm0 : ‖b 0‖ = m := by
    rw [hb0, norm_smul, hn, Real.norm_of_nonneg hm0.le, mul_one]
  have hsqrt := hb'.norm_sq.sqrt (by
    rw [hnorm0]
    exact pow_ne_zero 2 hm0.ne')
  have hnormd : HasDerivAt (fun s ↦ ‖b s‖) (2 * ⟪b 0, B'⟫ / (2 * √(‖b 0‖ ^ 2))) 0 :=
    hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
  have hne1 : ‖b 0‖ ≠ -1 := by
    rw [hnorm0]
    intro h
    linarith
  have hne2 : ‖b 0‖ ≠ 1 := by
    rw [hnorm0]
    exact hm1.ne
  have hJ := ((hasDerivAt_arcsin hne1 hne2).comp 0 hnormd).sub (hp'.const_mul π)
  have hloc : IsLocalMin (fun s ↦ arcsinDeficit (epigraphCone n (perturbPoint a (a j) w s))) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [perturbPoint_zero]
    exact hmin w s
  have hzero := hloc.hasDerivAt_eq_zero hJ
  have hI1 : Integrable (fun x ↦ supportFun a x * phi (supportFun a x) * ind x)
      (stdGaussian (ℝ ∙ n)ᗮ) := by
    refine (hint.const_inner n).neg.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.neg_apply, momentDerivative, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, inner_orthogonal x]
    ring
  have hI0 : Integrable (fun x ↦ phi (supportFun a x) * ind x) (stdGaussian (ℝ ∙ n)ᗮ) := by
    refine hint0.neg.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.neg_apply]
    ring
  set I1 := ∫ x, supportFun a x * phi (supportFun a x) * ind x ∂stdGaussian (ℝ ∙ n)ᗮ
  set I0 := ∫ x, phi (supportFun a x) * ind x ∂stdGaussian (ℝ ∙ n)ᗮ
  have hinnerB : ⟪n, B'⟫ = √(2 * π) * -I1 := by
    rw [hB', real_inner_smul_right, ← integral_inner hint n, ← integral_neg]
    congr 2
    ext x
    simp only [momentDerivative, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, inner_orthogonal x]
    ring
  have hp0 : ∫ x, -phi (supportFun a x) * ind x ∂stdGaussian (ℝ ∙ n)ᗮ = -I0 := by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  rw [hb0, real_inner_smul_left, hinnerB, ← hb0, hnorm0, Real.sqrt_sq hm0.le, hp0] at hzero
  have h1 : 2 * (m * (√(2 * π) * -I1)) / (2 * m) = -(√(2 * π) * I1) := by
    rw [div_eq_iff (mul_pos two_pos hm0).ne']
    ring
  rw [h1] at hzero
  have hr : 0 < √(1 - m ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h3 : -(√(2 * π) * I1) = π * -I0 * √(1 - m ^ 2) := by
    rw [← div_eq_iff hr.ne']
    have e : 1 / √(1 - m ^ 2) * -(√(2 * π) * I1) = -(√(2 * π) * I1) / √(1 - m ^ 2) := by ring
    linarith
  have hκ := sqrt_pi_div_two_pos
  have hS := sqrt_two_pi_eq
  have hπ : π = 2 * √(π / 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h5 : √(π / 2) * (I1 - √(π / 2) * √(1 - m ^ 2) * I0) = 0 := by
    linear_combination (-1 / 2 : ℝ) * h3 - (I1 / 2) * hS + (√(1 - m ^ 2) * I0 / 2) * hπ
  have h6 := (mul_eq_zero.1 h5).resolve_left hκ.ne'
  have hconv : ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ =
      ∫ x, (supportFun a x * phi (supportFun a x) * ind x -
        √(π / 2) * √(1 - m ^ 2) * (phi (supportFun a x) * ind x)) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    rw [← integral_indicator (isClosed_normalCone a (a j)).measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ normalCone a (a j)
    · simp only [hind, indicator_of_mem hx]
      ring
    · simp only [hind, indicator_of_notMem hx]
      ring
  rw [hconv, integral_sub hI1 (hI0.const_mul _), integral_const_mul]
  linarith

end B0049
