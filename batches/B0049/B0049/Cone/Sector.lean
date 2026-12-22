module

public import B0049.Statements.Main
public import B0049.Gaussian.Split
public import B0049.Gaussian.Linear
public import B0049.OneDim.Sector

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

theorem integral_indicator_Ici_mul (c : ℝ) :
    ∫ t, (Ici c).indicator (fun t ↦ t) t ∂gaussianReal 0 1 = phi c := by
  rw [integral_gaussianReal_eq, ← integral_Ici_mul_phi c, ← integral_indicator measurableSet_Ici]
  congr 1
  ext t
  by_cases h : t ∈ Ici c
  · simp [indicator, h, mul_comm]
  · simp [indicator, h]

theorem integral_phi_mul_abs (k : ℝ) :
    ∫ t, phi (k * |t|) ∂gaussianReal 0 1 = (√(2 * π))⁻¹ * (1 + k ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq]
  have e : ∀ t : ℝ, phi t • phi (k * |t|) = (2 * π)⁻¹ * exp (-((1 + k ^ 2) / 2) * t ^ 2) := by
    intro t
    simp only [smul_eq_mul, phi]
    rw [show (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) * ((√(2 * π))⁻¹ * exp (-(k * |t|) ^ 2 / 2)) =
      (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (exp (-t ^ 2 / 2) * exp (-(k * |t|) ^ 2 / 2)) by ring,
      inv_sqrt_two_pi_sq, ← exp_add, mul_pow, sq_abs]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  have hb : 0 < 1 + k ^ 2 := by positivity
  rw [show π / ((1 + k ^ 2) / 2) = (2 * π) / (1 + k ^ 2) by field_simp,
    Real.sqrt_div' _ hb.le, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √(1 + k ^ 2) := Real.sqrt_pos.2 hb
  rw [← inv_sqrt_two_pi_sq]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem sector_mass_moment {e₀ e₁ : E} (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    (stdGaussian E {x | |⟪e₁, x⟫| * cos θ ≤ ⟪e₀, x⟫ * sin θ}).toReal = θ / π ∧
      √(2 * π) • ∫ x in {x | |⟪e₁, x⟫| * cos θ ≤ ⟪e₀, x⟫ * sin θ}, x ∂stdGaussian E =
        sin θ • e₀ := by
  set K := {x : E | |⟪e₁, x⟫| * cos θ ≤ ⟪e₀, x⟫ * sin θ}
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hKc : IsClosed K := isClosed_le (by fun_prop) (by fun_prop)
  set W := (ℝ ∙ e₀)ᗮ
  have he₁W : e₁ ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_right.2 h₀₁
  set f : W := ⟨e₁, he₁W⟩
  have hf : ‖f‖ = 1 := h₁
  set k := cos θ / sin θ
  have hmem : ∀ (w : W) (t : ℝ), t • e₀ + (w : E) ∈ K ↔ k * |⟪f, w⟫| ≤ t := by
    intro w t
    have hw : ⟪e₀, (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    have i1 : ⟪e₁, t • e₀ + (w : E)⟫ = ⟪f, w⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_comm, h₀₁, mul_zero, zero_add]
      rfl
    have i0 : ⟪e₀, t • e₀ + (w : E)⟫ = t := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h₀, hw]
      ring
    simp only [K, mem_ofPred_eq, i1, i0]
    rw [show k * |⟪f, w⟫| = |⟪f, w⟫| * cos θ / sin θ by simp only [k]; ring, div_le_iff₀ hs]
  have hmass : (stdGaussian E K).toReal = θ / π := by
    have hint : Integrable (K.indicator (1 : E → ℝ)) (stdGaussian E) :=
      (integrable_const 1).indicator hKc.measurableSet
    rw [← measureReal_def, ← integral_indicator_one hKc.measurableSet,
      (integral_split e₀ h₀ hint).1]
    have hin : ∀ w : W, ∫ t, K.indicator (1 : E → ℝ) (t • e₀ + (w : E)) ∂gaussianReal 0 1 =
        tail (k * |⟪f, w⟫|) := by
      intro w
      rw [← gaussianReal_real_Ici, ← integral_indicator_one measurableSet_Ici]
      congr 1
      ext t
      by_cases h : k * |⟪f, w⟫| ≤ t
      · simp only [indicator_of_mem ((hmem w t).2 h),
          indicator_of_mem (show t ∈ Ici (k * |⟪f, w⟫|) from h), Pi.one_apply]
      · simp only [indicator_of_notMem (fun h' ↦ h ((hmem w t).1 h')),
          indicator_of_notMem (show t ∉ Ici (k * |⟪f, w⟫|) from h)]
    simp_rw [hin]
    have := integral_comp_inner (E := W) f (ψ := fun t ↦ tail (k * |t|))
      ((continuous_tail.comp (continuous_const.mul continuous_abs)).stronglyMeasurable)
    rw [this, hf]
    simp only [one_mul]
    rw [integral_gaussianReal_eq]
    rw [integral_even (f := fun t ↦ phi t • tail (k * |t|)) (fun t ↦ by simp [phi_neg]),
      ← sector_mass_cot hθ0 hθ1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [abs_of_pos (show (0 : ℝ) < t from ht), k]
  refine ⟨hmass, ?_⟩
  have hidE : Integrable (fun x : E ↦ x) (stdGaussian E) := IsGaussian.integrable_id
  have hidW : Integrable (fun w : W ↦ (w : E)) (stdGaussian W) :=
    (IsGaussian.integrable_id (μ := stdGaussian W)).norm.mono'
      (continuous_subtype_val.aestronglyMeasurable) (ae_of_all _ fun w ↦ le_refl _)
  have hidR : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := IsGaussian.integrable_id
  rw [← integral_indicator hKc.measurableSet,
    (integral_split e₀ h₀ (hidE.indicator hKc.measurableSet)).1]
  have hin : ∀ w : W, ∫ t, K.indicator (fun x ↦ x) (t • e₀ + (w : E)) ∂gaussianReal 0 1 =
      phi (k * |⟪f, w⟫|) • e₀ + tail (k * |⟪f, w⟫|) • (w : E) := by
    intro w
    set c := k * |⟪f, w⟫|
    have e : (fun t ↦ K.indicator (fun x ↦ x) (t • e₀ + (w : E))) =
        fun t ↦ (Ici c).indicator (fun t ↦ t) t • e₀ +
          (Ici c).indicator (1 : ℝ → ℝ) t • (w : E) := by
      ext t
      by_cases h : c ≤ t
      · simp only [indicator_of_mem ((hmem w t).2 h), indicator_of_mem (show t ∈ Ici c from h),
          Pi.one_apply, one_smul]
      · simp only [indicator_of_notMem (fun h' ↦ h ((hmem w t).1 h')),
          indicator_of_notMem (show t ∉ Ici c from h), zero_smul, add_zero]
    rw [e, integral_add ((hidR.indicator measurableSet_Ici).smul_const _)
      (((integrable_const 1).indicator measurableSet_Ici).smul_const _), integral_smul_const,
      integral_smul_const, integral_indicator_Ici_mul, integral_indicator_one measurableSet_Ici,
      gaussianReal_real_Ici]
  simp_rw [hin]
  have hcont1 : Continuous fun w : W ↦ phi (k * |⟪f, w⟫|) :=
    continuous_phi.comp (continuous_const.mul (continuous_abs.comp (continuous_const.inner
      continuous_id)))
  have hcont2 : Continuous fun w : W ↦ tail (k * |⟪f, w⟫|) :=
    continuous_tail.comp (continuous_const.mul (continuous_abs.comp (continuous_const.inner
      continuous_id)))
  have hi1 : Integrable (fun w : W ↦ phi (k * |⟪f, w⟫|) • e₀) (stdGaussian W) :=
    (Integrable.of_bound hcont1.aestronglyMeasurable (phi 0) (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (phi_nonneg _)]
      exact phi_le _)).smul_const _
  have hi2 : Integrable (fun w : W ↦ tail (k * |⟪f, w⟫|) • (w : E)) (stdGaussian W) := by
    refine hidW.norm.mono' (hcont2.smul continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (tail_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (tail_le_one _)
  rw [integral_add hi1 hi2, integral_smul_const]
  have hsym : ∫ w : W, tail (k * |⟪f, w⟫|) • (w : E) ∂stdGaussian W = 0 := by
    have h := integral_map (μ := stdGaussian W) (φ := fun w ↦ -w) (by fun_prop)
      (f := fun w : W ↦ tail (k * |⟪f, w⟫|) • (w : E))
      (hcont2.smul continuous_subtype_val).aestronglyMeasurable
    rw [stdGaussian_map_neg] at h
    simp only [inner_neg_right, abs_neg, Submodule.coe_neg, smul_neg, integral_neg] at h
    have h2 : (2 : ℝ) • ∫ w : W, tail (k * |⟪f, w⟫|) • (w : E) ∂stdGaussian W = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hsym, add_zero]
  have h3 := integral_comp_inner (E := W) f (ψ := fun t ↦ phi (k * |t|))
    ((continuous_phi.comp (continuous_const.mul continuous_abs)).stronglyMeasurable)
  rw [h3, hf]
  simp only [one_mul]
  rw [integral_phi_mul_abs, smul_smul]
  congr 1
  have hk : 1 + k ^ 2 = (sin θ)⁻¹ ^ 2 := by
    simp only [k]
    rw [div_pow, inv_pow]
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hk, Real.sqrt_sq (inv_nonneg.2 hs.le),
    inv_inv]
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem planarSector_eq (d : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    planarSector d hd θ = {x | |⟪EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ), x⟫| *
      cos θ ≤ ⟪EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), x⟫ * sin θ} := by
  ext x
  simp [planarSector, EuclideanSpace.inner_single_left]

theorem sector_equality (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    gaussianMass (planarSector d hd (π * p)) = p ∧
      ‖gaussianFirstMoment (planarSector d hd (π * p))‖ = sin (π * p) / √(2 * π) := by
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  have hθ0 : 0 < π * p := mul_pos pi_pos hp0
  have hθ1 : π * p ≤ π / 2 := by nlinarith [pi_pos]
  obtain ⟨hm, hb⟩ := sector_mass_moment (E := EuclideanSpace ℝ (Fin d)) (hon.1 ⟨0, by omega⟩)
    (hon.1 ⟨1, by omega⟩) (hon.2 (by simp [Fin.ext_iff])) hθ0 hθ1
  beta_reduce at hm hb
  rw [← planarSector_eq d hd] at hm hb
  refine ⟨?_, ?_⟩
  · rw [gaussianMass, hm]
    field_simp
  · have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have h := congrArg norm hb
    rw [norm_smul, norm_smul, hon.1, mul_one, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos]))] at h
    rw [gaussianFirstMoment, eq_div_iff h2.ne', mul_comm, h]

end B0049
