module

public import B0068.Basic
public import B0049.Cone.Sector

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049 InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussianMass_wedge {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h0 : 0 < angle u v)
    (h1 : angle u v < π) :
    gaussianMass {g | ⟪u, g⟫ ≤ 0 ∧ ⟪v, g⟫ ≤ 0} = (π - angle u v) / (2 * π) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hplus := norm_add_unit_eq hu hv
  have hminus := norm_add_unit_eq hu (neg_ne_zero.2 hv)
  obtain ⟨θ, hθ⟩ : ∃ θ, angle u v = θ := ⟨_, rfl⟩
  rw [hθ] at h0 h1 hplus ⊢
  rw [angle_neg_right, hθ, show (π - θ) / 2 = π / 2 - θ / 2 by ring, cos_pi_div_two_sub,
    norm_neg, smul_neg, ← sub_eq_add_neg] at hminus
  have hc0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs0 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, cos (θ / 2) = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, sin (θ / 2) = s := ⟨_, rfl⟩
  rw [hc] at hc0 hplus
  rw [hs] at hs0 hminus
  obtain ⟨a, ha⟩ : ∃ a, ‖u‖⁻¹ • u = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ‖v‖⁻¹ • v = b := ⟨_, rfl⟩
  rw [ha, hb] at hplus hminus
  have hua : u = ‖u‖ • a := by rw [← ha, smul_inv_smul₀ hu0.ne']
  have hvb : v = ‖v‖ • b := by rw [← hb, smul_inv_smul₀ hv0.ne']
  have hna : ‖a‖ = 1 := by rw [← ha]; exact norm_smul_inv_norm hu
  have hnb : ‖b‖ = 1 := by rw [← hb]; exact norm_smul_inv_norm hv
  have hc1 : c ≠ 0 := hc0.ne'
  have hs1 : s ≠ 0 := hs0.ne'
  set e₀ : E := -((2 * c)⁻¹ • (a + b)) with he₀
  set e₁ : E := (2 * s)⁻¹ • (a - b) with he₁
  have he₀n : ‖e₀‖ = 1 := by
    rw [he₀, norm_neg, norm_smul, hplus, norm_inv, Real.norm_of_nonneg (by linarith),
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc1)]
  have he₁n : ‖e₁‖ = 1 := by
    rw [he₁, norm_smul, hminus, norm_inv, Real.norm_of_nonneg (by linarith),
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hs1)]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    rw [he₀, he₁, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      (real_inner_add_sub_eq_zero_iff a b).2 (hna.trans hnb.symm)]
    simp
  have hc2 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp
  have hs2 : s * (2 * s)⁻¹ = 1 / 2 := by field_simp
  have hae : a = (-c) • e₀ + s • e₁ := by
    rw [he₀, he₁, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul, hc2, hs2]
    module
  have hbe : b = (-c) • e₀ - s • e₁ := by
    rw [he₀, he₁, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul, hc2, hs2]
    module
  have hug : ∀ g, ⟪u, g⟫ = ‖u‖ * (-c * ⟪e₀, g⟫ + s * ⟪e₁, g⟫) := fun g ↦ by
    conv_lhs => rw [hua, hae]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hvg : ∀ g, ⟪v, g⟫ = ‖v‖ * (-c * ⟪e₀, g⟫ - s * ⟪e₁, g⟫) := fun g ↦ by
    conv_lhs => rw [hvb, hbe]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hset : {g : E | ⟪u, g⟫ ≤ 0 ∧ ⟪v, g⟫ ≤ 0} =
      {g | |⟪e₁, g⟫| * cos (π / 2 - θ / 2) ≤ ⟪e₀, g⟫ * sin (π / 2 - θ / 2)} := by
    ext g
    simp only [mem_ofPred_eq]
    rw [hug, hvg, cos_pi_div_two_sub, sin_pi_div_two_sub, hc, hs]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : -c * ⟪e₀, g⟫ + s * ⟪e₁, g⟫ ≤ 0 := by nlinarith
      have h2' : -c * ⟪e₀, g⟫ - s * ⟪e₁, g⟫ ≤ 0 := by nlinarith
      rcases abs_cases ⟪e₁, g⟫ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    · intro h
      have h3 := le_abs_self ⟪e₁, g⟫
      have h4 := neg_abs_le ⟪e₁, g⟫
      have h5 : s * ⟪e₁, g⟫ ≤ c * ⟪e₀, g⟫ := by nlinarith
      have h6 : -(s * ⟪e₁, g⟫) ≤ c * ⟪e₀, g⟫ := by nlinarith
      constructor <;> nlinarith
  have hφ0 : 0 < π / 2 - θ / 2 := by linarith
  have hφ1 : π / 2 - θ / 2 ≤ π / 2 := by linarith
  have hsec := (sector_mass_moment he₀n he₁n he₀₁ hφ0 hφ1).1
  rw [gaussianMass, hset, hsec, div_eq_div_iff (by positivity) (by positivity)]
  ring

end B0068
