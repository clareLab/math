module

public import B0199.Moment.Means.PaddedMean

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open Filter Topology

theorem tendsto_norm_div_of_bound {S : ℝ → ℂ} {N e : ℝ → ℝ} (hN : ∀ᶠ H in atTop, 0 < N H)
    (he : Tendsto e atTop (𝓝 0)) (hS : ∀ᶠ H in atTop, ‖S H‖ ≤ e H * N H) :
    Tendsto (fun H => ‖S H‖ / N H) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [hN] with H hH
    exact div_nonneg (norm_nonneg _) hH.le
  · filter_upwards [hN, hS] with H hH hSH
    rw [div_le_iff₀ hH]
    exact hSH

theorem tendsto_loglog : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem tendsto_exp_decay (t n : ℕ) (hn : n ≠ 0) (C : ℝ) :
    Tendsto (fun H : ℝ => Real.exp (C * (1 + Real.log (Real.log H)) ^ n) *
      Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3)))
      atTop (𝓝 0) := by
  have hg : Tendsto (fun H : ℝ => Real.exp (-(1 + Real.log (Real.log H)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_loglog)
  refine squeeze_zero' (Eventually.of_forall fun H => by positivity) ?_ hg
  filter_upwards [eventually_exp_gap t n (C + 1), tendsto_loglog.eventually_ge_atTop 0]
    with H hgap hb
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpow : 1 + Real.log (Real.log H) ≤ (1 + Real.log (Real.log H)) ^ n :=
    le_self_pow₀ (by linarith) hn
  rw [neg_div]
  nlinarith

theorem phase_sum_limit {S : ℝ → ℂ} {N bad W : ℝ → ℝ} (t : ℕ) {R C₁ C₂ C₃ : ℝ} (hR : 0 ≤ R)
    (hN : ∀ᶠ H in atTop, 0 < N H)
    (hbad : ∀ᶠ H in atTop, bad H * Real.log (Real.log H) ≤ C₁ * N H)
    (hW : ∀ᶠ H in atTop,
      W H ≤ C₂ * N H * Real.exp (C₃ * (1 + Real.log (Real.log H)) ^ 3))
    (hS : ∀ᶠ H in atTop, ‖S H‖ ≤ R * bad H +
      W H * Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3))) :
    Tendsto (fun H => ‖S H‖ / N H) atTop (𝓝 0) := by
  have h1 : Tendsto (fun H : ℝ => R * C₁ * (Real.log (Real.log H))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_loglog).const_mul (R * C₁)
    rwa [mul_zero] at this
  have h2 := (tendsto_exp_decay t 3 (by norm_num) C₃).const_mul C₂
  rw [mul_zero] at h2
  have he := h1.add h2
  rw [add_zero] at he
  refine tendsto_norm_div_of_bound hN he ?_
  filter_upwards [hN, hbad, hW, hS, tendsto_loglog.eventually_gt_atTop 0]
    with H hNH hbadH hWH hSH hb
  have hbad' : bad H ≤ C₁ * N H / Real.log (Real.log H) := (le_div_iff₀ hb).mpr hbadH
  calc ‖S H‖ ≤ R * bad H +
        W H * Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3)) := hSH
    _ ≤ R * (C₁ * N H / Real.log (Real.log H)) +
        C₂ * N H * Real.exp (C₃ * (1 + Real.log (Real.log H)) ^ 3) *
          Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbad' hR)
        (mul_le_mul_of_nonneg_right hWH (Real.exp_pos _).le)
    _ = (R * C₁ * (Real.log (Real.log H))⁻¹ +
        C₂ * (Real.exp (C₃ * (1 + Real.log (Real.log H)) ^ 3) *
          Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3)))) *
        N H := by ring

end B0199.Moment.Means
