module

public import B0049.Cone.General
public import B0049.Gaussian.Linear
public import B0049.OneDim.Mills

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussianMass_le_half {K : Set E} {v : E} (hv : v ≠ 0) (hK : K ⊆ {x | 0 ≤ ⟪v, x⟫}) :
    gaussianMass K ≤ 1 / 2 := by
  unfold gaussianMass
  have h := measure_mono (μ := stdGaussian E) hK
  rw [stdGaussian_halfSpace hv] at h
  have : (stdGaussian E K).toReal ≤ (1 / 2 : ENNReal).toReal :=
    ENNReal.toReal_mono (by simp) h
  simpa using this

theorem integral_pos_part_inner {e : E} (he : ‖e‖ = 1) :
    ∫ x, max ⟪e, x⟫ 0 ∂stdGaussian E = phi 0 := by
  rw [integral_comp_inner e (ψ := fun t ↦ max t 0)
    (continuous_id.max continuous_const).stronglyMeasurable, he]
  simp only [one_mul]
  exact integral_max_zero_gaussianReal

theorem inner_scaledFirstMoment_le {K : Set E} (hK : MeasurableSet K) {e : E} (he : ‖e‖ = 1) :
    ⟪e, scaledFirstMoment K⟫ ≤ 1 := by
  have hid : Integrable (fun x : E ↦ x) (stdGaussian E) := IsGaussian.integrable_id
  have hie : Integrable (fun x : E ↦ ⟪e, x⟫) (stdGaussian E) := hid.const_inner e
  unfold scaledFirstMoment gaussianFirstMoment
  rw [real_inner_smul_right, ← integral_inner hid.integrableOn]
  have h1 : ∫ x in K, ⟪e, x⟫ ∂stdGaussian E ≤ ∫ x, max ⟪e, x⟫ 0 ∂stdGaussian E := by
    rw [← integral_indicator hK]
    refine integral_mono (hie.indicator hK) (hie.sup (integrable_const 0)) fun x ↦ ?_
    by_cases hx : x ∈ K
    · simp [indicator, hx]
    · simp [indicator, hx]
  rw [integral_pos_part_inner he, phi] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one] at h1
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  calc √(2 * π) * ∫ x in K, ⟪e, x⟫ ∂stdGaussian E ≤ √(2 * π) * (√(2 * π))⁻¹ :=
        mul_le_mul_of_nonneg_left h1 h2.le
    _ = 1 := mul_inv_cancel₀ h2.ne'

theorem norm_scaledFirstMoment_le_one {K : Set E} (hK : MeasurableSet K) :
    ‖scaledFirstMoment K‖ ≤ 1 := by
  rcases eq_or_ne (scaledFirstMoment K) 0 with h | h
  · rw [h, norm_zero]
    exact zero_le_one
  have hn : 0 < ‖scaledFirstMoment K‖ := norm_pos_iff.2 h
  have he : ‖‖scaledFirstMoment K‖⁻¹ • scaledFirstMoment K‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := inner_scaledFirstMoment_le hK he
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
  have e : ‖scaledFirstMoment K‖⁻¹ * ‖scaledFirstMoment K‖ ^ 2 = ‖scaledFirstMoment K‖ := by
    field_simp
  linarith

theorem sin_le_iff_arcsin {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    sin (π * p) ≤ m ↔ π * p ≤ arcsin m := by
  have h1 : -(π / 2) ≤ π * p := by nlinarith [pi_pos]
  have h2 : π * p ≤ π / 2 := by nlinarith [pi_pos]
  constructor
  · intro h
    rw [← arcsin_sin h1 h2]
    exact arcsin_le_arcsin h
  · intro h
    have := sin_le_sin_of_le_of_le_pi_div_two h1 (arcsin_le_pi_div_two m) h
    rwa [sin_arcsin (by linarith) hm1] at this

end B0049
