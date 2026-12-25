module

public import B0124.Simplex.Substitution

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem tendsto_threshold {b : ℕ → ℝ} (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) :
    Tendsto b atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / k < gaussianTail M :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (gaussianTail_pos M))
  filter_upwards [h1, eventually_ge_atTop 2] with k hk hk2
  by_contra hc
  have := antitone_gaussianTail (le_of_lt (lt_of_not_ge hc))
  rw [hb k hk2] at this
  linarith

theorem tendsto_mul_gaussianTail_threshold {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) (s : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * gaussianTail (b k + s / b k)) atTop (𝓝 (exp (-s))) := by
  refine ((tendsto_gaussianTail_add_div_div s).comp (tendsto_threshold hb)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [Function.comp_apply, hb k hk]
  field_simp

theorem tendsto_mul_phi_div_threshold {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * phi (b k) / b k) atTop (𝓝 1) := by
  refine (tendsto_phi_div_mul_gaussianTail.comp (tendsto_threshold hb)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [Function.comp_apply, hb k hk]
  field_simp

theorem tendsto_gaussianTail_sum_div {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (s t : ℝ) :
    Tendsto (fun x ↦ gaussianTail ((x + s / x + (x + t / x)) / √(2 + 2 * ρ)) / gaussianTail x)
      atTop (𝓝 0) := by
  set c := √(2 + 2 * ρ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c < 2 := by
    rw [hc, Real.sqrt_lt' (by norm_num)]
    linarith
  set θ := 2 / c with hθ
  have hθ1 : 1 < θ := by rw [hθ, one_lt_div hc0]; exact hc2
  set m := |s + t| / c with hm
  have hm0 : 0 ≤ m := div_nonneg (abs_nonneg _) hc0.le
  have hu := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hfrac : Tendsto (fun x : ℝ ↦ (x⁻¹ + 1) / (θ - m * x⁻¹)) atTop (𝓝 (1 / θ)) := by
    have h := (hu.add (tendsto_const_nhds (x := (1 : ℝ)))).div
      ((tendsto_const_nhds (x := θ)).sub ((tendsto_const_nhds (x := m)).mul hu))
      (show θ - m * 0 ≠ 0 by simp; linarith)
    have e : (0 + 1 : ℝ) / (θ - m * 0) = 1 / θ := by simp
    rw [e] at h
    exact h
  have hP : Tendsto (fun x : ℝ ↦ (x ^ 2 - (θ * x - m) ^ 2) / 2) atTop atBot := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 - θ ^ 2) / 2 * x + θ * m) atTop atBot :=
      tendsto_atBot_add_const_right _ _ ((tendsto_id.const_mul_atTop_of_neg (by nlinarith)))
    have h2 := (tendsto_id (α := ℝ) (x := atTop)).atTop_mul_atBot₀ h1
    have h3 := tendsto_atBot_add_const_right _ (-(m ^ 2 / 2)) h2
    refine h3.congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [id]
    ring
  have hE := Real.tendsto_exp_atBot.comp hP
  have hup := hfrac.mul hE
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun x ↦ div_nonneg (gaussianTail_nonneg _) (gaussianTail_nonneg _)
  · filter_upwards [eventually_ge_atTop (max 1 ((m + 1) / (θ - 1)))] with x hx
    have hx1 : 1 ≤ x := le_of_max_le_left hx
    have hx0 : 0 < x := by linarith
    have hxm : (m + 1) / (θ - 1) ≤ x := le_of_max_le_right hx
    have hz0 : 0 < θ * x - m := by
      rw [div_le_iff₀ (by linarith)] at hxm
      nlinarith
    have hlow : θ * x - m ≤ (x + s / x + (x + t / x)) / c := by
      have h1 : -|s + t| ≤ (s + t) / x := by
        rw [le_div_iff₀ hx0]
        nlinarith [neg_abs_le (s + t), abs_nonneg (s + t)]
      have e : (x + s / x + (x + t / x)) / c = θ * x + (s + t) / x / c := by
        rw [hθ]
        field_simp
        ring
      rw [e, hm]
      have : -|s + t| / c ≤ (s + t) / x / c := div_le_div_of_nonneg_right h1 hc0.le
      have e2 : -|s + t| / c = -(|s + t| / c) := by ring
      linarith
    have hT := gaussianTail_pos x
    have h1 : gaussianTail ((x + s / x + (x + t / x)) / c) ≤ phi (θ * x - m) / (θ * x - m) :=
      (antitone_gaussianTail hlow).trans (gaussianTail_le_phi_div hz0)
    have h2 := phi_div_one_add_le_gaussianTail hx0.le
    have hp := phi_pos x
    calc gaussianTail ((x + s / x + (x + t / x)) / c) / gaussianTail x ≤
          (phi (θ * x - m) / (θ * x - m)) / (phi x / (1 + x)) :=
          div_le_div₀ (div_nonneg (phi_nonneg _) hz0.le) h1 (by positivity) h2
      _ = (x⁻¹ + 1) / (θ - m * x⁻¹) * rexp ((x ^ 2 - (θ * x - m) ^ 2) / 2) := by
          rw [phi_eq_mul_exp x (θ * x - m)]
          field_simp

theorem tendsto_bivariateNormalLowerOrthant_pow {ρ : ℝ} (hρ1 : -1 < ρ) (hρ2 : ρ < 1) {b : ℕ → ℝ}
    (hb : ∀ k : ℕ, 2 ≤ k → gaussianTail (b k) = 1 / k) (s t : ℝ) :
    Tendsto (fun k : ℕ ↦ bivariateNormalLowerOrthant ρ (b k + s / b k) (b k + t / b k) ^ (k - 1))
      atTop (𝓝 (exp (-(exp (-s) + exp (-t))))) := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hS := tendsto_mul_gaussianTail_threshold hb s
  have hT := tendsto_mul_gaussianTail_threshold hb t
  have hQ : Tendsto (fun k : ℕ ↦ (k : ℝ) * gaussianTail ((b k + s / b k + (b k + t / b k)) /
      √(2 + 2 * ρ))) atTop (𝓝 0) := by
    refine ((tendsto_gaussianTail_sum_div hρ1 hρ2 s t).comp (tendsto_threshold hb)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [Function.comp_apply, hb k hk]
    field_simp
  have hw : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 - bivariateNormalLowerOrthant ρ (b k + s / b k)
      (b k + t / b k))) atTop (𝓝 (exp (-s) + exp (-t))) := by
    have hlo := (hS.add hT).sub hQ
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (hS.add hT) (fun k ↦ ?_) fun k ↦ ?_
    · have h := le_one_sub_bivariateNormalLowerOrthant hρ1 hρ2 (b k + s / b k) (b k + t / b k)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp only
      nlinarith
    · have h := one_sub_bivariateNormalLowerOrthant_le hρ (b k + s / b k) (b k + t / b k)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp only
      nlinarith
  have h := tendsto_one_sub_pow (w := fun k ↦ 1 - bivariateNormalLowerOrthant ρ (b k + s / b k)
    (b k + t / b k)) (fun k ↦ sub_nonneg.2 (bivariateNormalLowerOrthant_le_one _ _ _))
    (fun k ↦ sub_le_self _ (bivariateNormalLowerOrthant_nonneg _ _ _)) hw
  simpa using h

end B0124
