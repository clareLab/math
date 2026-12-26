module

public import B0070.Normal.Bivariate

@[expose] public section

namespace B0070

open MeasureTheory Real Set Filter Topology

theorem halfSpaceNoiseStability_sub_le_of_deriv_le {a q₁ q₂ C : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (h0 : 0 ≤ q₁) (h12 : q₁ ≤ q₂) (h1 : q₂ ≤ 1)
    (hC : ∀ q ∈ Ioo q₁ q₂, 2 * normalCdf (√(1 - a ^ 2) / (1 + a) * normalQuantile q) ≤ C) :
    0 ≤ halfSpaceNoiseStability a q₂ - halfSpaceNoiseStability a q₁ ∧
      halfSpaceNoiseStability a q₂ - halfSpaceNoiseStability a q₁ ≤ C * (q₂ - q₁) := by
  have hmem : ∀ q ∈ interior (Icc q₁ q₂), q ∈ Ioo (0 : ℝ) 1 := by
    intro q hq
    rw [interior_Icc] at hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hcont := (continuous_halfSpaceNoiseStability ha).continuousOn (s := Icc q₁ q₂)
  have hdiff : DifferentiableOn ℝ (halfSpaceNoiseStability a) (interior (Icc q₁ q₂)) :=
    fun q hq ↦ (hasDerivAt_halfSpaceNoiseStability_right ha
      (hmem q hq)).differentiableAt.differentiableWithinAt
  constructor
  · have := monotoneOn_of_deriv_nonneg (convex_Icc q₁ q₂) hcont hdiff fun q hq ↦ by
      rw [(hasDerivAt_halfSpaceNoiseStability_right ha (hmem q hq)).deriv]
      have := normalCdf_nonneg (√(1 - a ^ 2) / (1 + a) * normalQuantile q)
      positivity
    linarith [this ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12]
  · refine (convex_Icc q₁ q₂).image_sub_le_mul_sub_of_deriv_le hcont hdiff (fun q hq ↦ ?_)
      q₁ ⟨le_rfl, h12⟩ q₂ ⟨h12, le_rfl⟩ h12
    rw [(hasDerivAt_halfSpaceNoiseStability_right ha (hmem q hq)).deriv]
    rw [interior_Icc] at hq
    exact hC q hq

theorem sqrt_one_sub_sq_div_one_add_sq {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) :
    (√(1 - σ ^ 2) / (1 + σ)) ^ 2 = (1 - σ) / (1 + σ) := by
  have h1 := one_add_pos_of_mem hσ
  rw [div_pow, Real.sq_sqrt (one_sub_sq_pos hσ).le]
  field_simp
  ring

theorem sqrt_one_sub_sq_div_one_add_le_one {σ : ℝ} (hσ : 0 ≤ σ) :
    √(1 - σ ^ 2) / (1 + σ) ≤ 1 := by
  rw [div_le_one (by linarith)]
  have : √(1 - σ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  linarith

theorem deriv_halfSpaceNoiseStability_le {b q : ℝ} (hb : 0 ≤ b)
    (hq : q ∈ Ioo 0 1) (hq2 : q ≤ 2 * (1 - normalCdf b)) :
    2 * normalCdf (√(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) / (1 + (4 * (1 + b) ^ 2)⁻¹) *
      normalQuantile q) ≤ 16 * (1 - normalCdf b) := by
  set p := 1 - normalCdf b with hp
  set σ := (4 * (1 + b) ^ 2)⁻¹ with hσ
  set l := √(1 - σ ^ 2) / (1 + σ) with hl
  have hs : 1 ≤ 1 + b := by linarith
  have hσ0 : 0 < σ := by positivity
  have hσ4 : σ ≤ 1 / 4 := by
    rw [hσ, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hσm : σ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := sqrt_one_sub_sq_div_one_add_le_one hσ0.le
  have hp0 : 0 < p := by linarith [normalCdf_lt_one b]
  rcases le_or_gt (1 / 8) p with h8 | h8
  · have := normalCdf_le_one (l * normalQuantile q)
    linarith
  have hβm : 1 - 2 * p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set β := normalQuantile (1 - 2 * p) with hβ
  have hΦβ : normalCdf β = 1 - 2 * p := normalCdf_normalQuantile hβm
  have hβ0 : 0 < β := by
    rw [← strictMono_normalCdf.lt_iff_lt, hΦβ, normalCdf_zero]
    linarith
  have hβb : β ≤ b := by
    rw [← strictMono_normalCdf.le_iff_le, hΦβ]
    linarith
  have h2p : 2 * p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hQq : normalQuantile q ≤ -β := by
    have h := normalQuantile_one_sub hβm
    rw [show 1 - (1 - 2 * p) = 2 * p by ring] at h
    rw [← h]
    exact strictMonoOn_normalQuantile.monotoneOn hq h2p hq2
  have hcdf : normalCdf (l * normalQuantile q) ≤ 1 - normalCdf (l * β) := by
    rw [← normalCdf_neg]
    exact strictMono_normalCdf.monotone (by nlinarith)
  have hl2 : 1 - l ^ 2 ≤ 2 * σ := by
    rw [hl, sqrt_one_sub_sq_div_one_add_sq hσm]
    rw [show 1 - (1 - σ) / (1 + σ) = 2 * σ / (1 + σ) by field_simp; ring]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hll : 1 - l ≤ 1 - l ^ 2 := by nlinarith
  have hσb : 2 * σ * b ^ 2 ≤ 1 / 2 := by
    rw [hσ]
    field_simp
    nlinarith
  have hσb' : 2 * σ * (b * (1 + b)) ≤ 1 / 2 := by
    rw [hσ]
    field_simp
    nlinarith
  have hclose := normalCdf_tail_le_of_close (x := l * β) (y := β) (by positivity)
    (by nlinarith) (by nlinarith [sq_nonneg β, mul_le_mul hβb hβb hβ0.le hb])
    (by
      have : (β - l * β) * (1 + β) = (1 - l) * (β * (1 + β)) := by ring
      rw [this]
      have hb1 : β * (1 + β) ≤ b * (1 + b) := by nlinarith
      nlinarith)
  rw [hΦβ] at hclose
  nlinarith

theorem halfSpaceNoiseStability_lipschitz {b q₁ q₂ : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ q₁)
    (h12 : q₁ ≤ q₂) (h1 : q₂ ≤ 1) (h2 : q₂ ≤ 2 * (1 - normalCdf b)) :
    0 ≤ halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ q₂ -
        halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ q₁ ∧
      halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ q₂ -
        halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ q₁ ≤
          16 * (1 - normalCdf b) * (q₂ - q₁) := by
  have hσ0 : 0 < (4 * (1 + b) ^ 2)⁻¹ := by positivity
  have hσ4 : (4 * (1 + b) ^ 2)⁻¹ < 1 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
  refine halfSpaceNoiseStability_sub_le_of_deriv_le ⟨by linarith, hσ4⟩ h0 h12 h1 fun q hq ↦ ?_
  exact deriv_halfSpaceNoiseStability_le hb ⟨by linarith [hq.1], by linarith [hq.2]⟩
    (by linarith [hq.2])

end B0070
