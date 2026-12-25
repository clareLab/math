module

public import B0124.Gaussian.Projection

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

theorem integral_mul_eq_integral_deriv {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    {C : ℝ} (hgC : ∀ t, |g t| ≤ C) (hg'C : ∀ t, |g' t| ≤ C) :
    ∫ t, t * g t ∂gaussianReal 0 1 = ∫ t, g' t ∂gaussianReal 0 1 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  have hg'm : Measurable g' := by
    have : g' = deriv g := funext fun t ↦ (hg t).deriv.symm
    rw [this]
    exact measurable_deriv g
  have hm1 : Measurable fun t : ℝ ↦ -(t * phi t) :=
    (continuous_id.mul continuous_phi).neg.measurable
  have h1 : Integrable (fun t ↦ g t * -(t * phi t)) := by
    refine ((integrable_pow_mul_phi 1).norm.const_mul C).mono'
      (hgc.measurable.mul hm1).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_neg, pow_one, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgC t) (norm_nonneg _)
  have h2 : Integrable (fun t ↦ g' t * phi t) := by
    refine (integrable_phi.const_mul C).mono' (hg'm.mul measurable_phi).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hg'C t) (phi_nonneg t)
  have h3 : Integrable (fun t ↦ g t * phi t) := by
    refine (integrable_phi.const_mul C).mono'
      (hgc.measurable.mul measurable_phi).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg t)]
    exact mul_le_mul_of_nonneg_right (hgC t) (phi_nonneg t)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := phi) (u' := g')
    (v' := fun t ↦ -(t * phi t)) (fun t _ ↦ hg t) (fun t _ ↦ hasDerivAt_phi t) h1 h2 h3
  rw [integral_gaussianReal_eq, integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  have e1 : (fun t ↦ phi t * (t * g t)) = fun t ↦ -(g t * -(t * phi t)) := by
    ext t
    ring
  rw [e1, integral_neg, key, neg_neg]
  congr 1
  ext t
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integral_inner_mul_eq_integral (v : E) {A A' : E → ℝ} (hA : Continuous A)
    (hA' : Continuous A') {C : ℝ} (hAC : ∀ x, |A x| ≤ C) (hA'C : ∀ x, |A' x| ≤ C)
    (hd : ∀ x, HasDerivAt (fun τ : ℝ ↦ A (x + τ • v)) (A' x) 0) :
    ∫ x, ⟪v, x⟫ * A x ∂stdGaussian E = ∫ x, A' x ∂stdGaussian E := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ x, A' x = 0 := fun x ↦ by
      have := hd x
      simp only [smul_zero, add_zero] at this
      exact this.unique (hasDerivAt_const 0 (A x))
    simp [h0]
  set c := ‖v‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hv
  obtain ⟨e, he1, hve⟩ : ∃ e : E, ‖e‖ = 1 ∧ v = c • e := by
    refine ⟨c⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne']
    · rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  have hint1 : Integrable (fun x ↦ ⟪v, x⟫ * A x) (stdGaussian E) := by
    refine ((integrable_inner_stdGaussian v).norm.const_mul C).mono'
      (by fun_prop : Continuous fun x ↦ ⟪v, x⟫ * A x).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (A x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hAC x) (norm_nonneg _)
  have hint2 : Integrable A' (stdGaussian E) :=
    (integrable_const C).mono' hA'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hA'C x)
  rw [(integral_split e he1 hint1).1, (integral_split e he1 hint2).1]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hin : ∀ t : ℝ, ⟪v, t • e + (w : E)⟫ = c * t := by
    intro t
    rw [hve, inner_smul_left, inner_smul_add_of_mem_orthogonal w.2 t, he1]
    simp
  simp only [hin]
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ A (s • e + w)) (A' (t • e + w) / c) t := by
    intro t
    have hτ : HasDerivAt (fun s : ℝ ↦ (s - t) / c) (1 / c) t :=
      ((hasDerivAt_id t).sub_const t).div_const c
    have h := (hd (t • e + w)).comp_of_eq t hτ (by simp)
    rw [mul_one_div] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    show A (s • e + w) = A (t • e + w + ((s - t) / c) • v)
    congr 1
    rw [hve, smul_smul, div_mul_cancel₀ _ hc0.ne', sub_smul]
    abel
  have hb1 : ∀ t : ℝ, |A (t • e + w)| ≤ max C (C / c) := fun t ↦ (hAC _).trans (le_max_left _ _)
  have hb2 : ∀ t : ℝ, |A' (t • e + w) / c| ≤ max C (C / c) := fun t ↦ by
    rw [abs_div, abs_of_pos hc0]
    exact (div_le_div_of_nonneg_right (hA'C _) hc0.le).trans (le_max_right _ _)
  have key := integral_mul_eq_integral_deriv hg hb1 hb2
  calc ∫ t, c * t * A (t • e + w) ∂gaussianReal 0 1
      = c * ∫ t, t * A (t • e + w) ∂gaussianReal 0 1 := by
        rw [← integral_const_mul]
        congr 1
        ext t
        ring
    _ = c * ∫ t, A' (t • e + w) / c ∂gaussianReal 0 1 := by rw [key]
    _ = ∫ t, A' (t • e + w) ∂gaussianReal 0 1 := by
        rw [integral_div]
        field_simp

end B0124
