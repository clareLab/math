module

public import B0197.Profile.Transport
public import B0197.Measure.Atomless

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem tendsto_apply_of_heisDist_tendsto [Fact (0 < k)] (G : HorizontalFields k)
    {z : ℕ → Heis k} (hz : Tendsto (fun n => heisDist 1 (z n)) atTop atTop) :
    Tendsto (fun n => G (z n)) atTop (𝓝 0) := by
  refine (zero_at_infty G).comp
    (tendsto_cocompact_of_tendsto_dist_comp_atTop (1 : Heis k) ?_)
  refine hz.congr fun n => ?_
  rw [dist_eq_heisDist, heisDist_comm]

theorem tendsto_pushforward_of_tendsto_apply [Fact (0 < k)]
    {ν : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    (hσs : StronglyMeasurable σ) (hσ1 : ∀ x, ‖σ x‖ ≤ 1)
    (hrep : ∀ G : HorizontalFields k, ν G = ∫ x, inner ℝ (σ x) (G x) ∂(variationMeasure ν))
    {τ : ℕ → Heis k ≃ₜ Heis k} (G : HorizontalFields k) {v : HorizontalSpace k}
    (hpt : ∀ y, Tendsto (fun n => G (τ n y)) atTop (𝓝 v)) :
    Tendsto (fun n => pushforward (τ n) ν G) atTop
      (𝓝 (∫ x, inner ℝ (σ x) v ∂(variationMeasure ν))) := by
  have e : ∀ n, pushforward (τ n) ν G = ∫ x, inner ℝ (σ x) (G (τ n x)) ∂(variationMeasure ν) :=
    fun n => by rw [pushforward_apply, hrep]; rfl
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖G‖)
    (fun n => hσs.aestronglyMeasurable.inner
      ((map_continuous G).comp (τ n).continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖σ x‖ * ‖G (τ n x)‖ ≤ 1 * ‖G‖ :=
          mul_le_mul (hσ1 x) (norm_zeroAtInfty_apply_le G _) (norm_nonneg _) zero_le_one
      _ = ‖G‖ := one_mul _
  · exact (continuous_const.inner continuous_id).tendsto v |>.comp (hpt x) |>.congr fun n => rfl

theorem heisDist_one_mul_ge (hk : 0 < k) (g y : Heis k) :
    heisDist 1 g - heisDist 1 y ≤ heisDist 1 (g * y) := by
  have h1 := heisDist_triangle hk 1 (g * y) g
  have h2 := heisDist_mul_left g y 1
  rw [mul_one] at h2
  rw [h2, heisDist_comm y 1] at h1
  linarith


theorem heisDist_one_dilation_eq (hk : 0 < k) {c : ℝ} (hc : 0 < c) (g : Heis k) :
    heisDist 1 (dilation c g) = c * heisDist 1 g := by
  have h := heisDist_dilation hk hc 1 g
  rwa [dilation_one] at h

theorem tendsto_two_zpow_of_tendsto_atBot {a : ℕ → ℤ} (ha : Tendsto a atTop atBot) :
    Tendsto (fun n => (2 : ℝ) ^ (a n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ha.eventually (eventually_le_atBot (-(N : ℤ))))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos two_pos _)]
  calc (2 : ℝ) ^ (a n) ≤ 2 ^ (-(N : ℤ)) := zpow_le_zpow_right₀ one_le_two (hn₀ n hn)
    _ = (2⁻¹) ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hN

theorem tendsto_pushforward_small_scale (hk : 0 < k) [Fact (0 < k)]
    {ν : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j ν = 0)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    {τ : ℕ → Heis k ≃ₜ Heis k} {p : ℕ → Heis k} (hτ : ∀ n y, τ n y = p n * dilation (s n) y)
    (G : HorizontalFields k) : Tendsto (fun n => pushforward (τ n) ν G) atTop (𝓝 0) := by
  obtain ⟨σ, hσs, hσ1, hrep⟩ := exists_representation ν
  have hmass := integral_inner_eq_zero_of_layerTransform hk hV hσs hσ1 hrep
  have hd : ∀ n y, heisDist (τ n y) (p n) = s n * heisDist 1 y := fun n y => by
    have h := heisDist_mul_left (p n) (dilation (s n) y) 1
    rw [mul_one] at h
    rw [hτ, h, heisDist_comm, heisDist_one_dilation_eq hk (hs0 n)]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hb : ∃ R, ∃ᶠ n in atTop, heisDist 1 (p (ns n)) ≤ R
  · obtain ⟨R, hR⟩ := hb
    obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hR
    have hmem : ∀ n, p (ns (φ n)) ∈ closedBall (1 : Heis k) R := fun n => by
      rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
      exact hφR n
    obtain ⟨p₀, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (1 : Heis k) R).tendsto_subseq hmem
    refine ⟨fun n => φ (ψ n), ?_⟩
    have hsub : Tendsto (fun n => ns (φ (ψ n))) atTop atTop :=
      hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hpt : ∀ y, Tendsto (fun n => G (τ (ns (φ (ψ n))) y)) atTop (𝓝 (G p₀)) := by
      intro y
      refine ((map_continuous G).tendsto p₀).comp ?_
      rw [tendsto_iff_dist_tendsto_zero]
      have hb2 : Tendsto (fun n => s (ns (φ (ψ n))) * heisDist 1 y +
          dist (p (ns (φ (ψ n)))) p₀) atTop (𝓝 0) := by
        have h1 := (hs.comp hsub).mul_const (heisDist 1 y)
        have h2 := tendsto_iff_dist_tendsto_zero.1 hlim
        have h3 := h1.add h2
        rw [zero_mul, zero_add] at h3
        exact h3
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hb2
      rw [dist_eq_heisDist, dist_eq_heisDist, ← hd]
      exact heisDist_triangle hk _ _ _
    have h := tendsto_pushforward_of_tendsto_apply hσs hσ1 hrep G hpt
    rwa [hmass] at h
  · simp only [not_exists, not_frequently, not_le] at hb
    refine ⟨fun n => n, ?_⟩
    have hp : Tendsto (fun n => heisDist 1 (p (ns n))) atTop atTop :=
      tendsto_atTop.2 fun R => (hb R).mono fun n h => h.le
    have hpt : ∀ y, Tendsto (fun n => G (τ (ns n) y)) atTop (𝓝 0) := by
      intro y
      refine tendsto_apply_of_heisDist_tendsto G ?_
      have h1 : Tendsto (fun n => heisDist 1 (p (ns n)) + -(s (ns n) * heisDist 1 y)) atTop
          atTop := hp.atTop_add ((hs.comp hns).mul_const (heisDist 1 y)).neg
      refine tendsto_atTop_mono (fun n => ?_) h1
      have h2 := heisDist_triangle hk 1 (τ (ns n) y) (p (ns n))
      rw [hd] at h2
      linarith
    have h := tendsto_pushforward_of_tendsto_apply hσs hσ1 hrep G hpt
    rwa [hmass] at h

theorem tendsto_pushforward_far (hk : 0 < k) [Fact (0 < k)]
    {ν : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j ν = 0)
    {c : ℝ} (hc : 0 < c) {τ : ℕ → Heis k ≃ₜ Heis k} {q : ℕ → Heis k}
    (hτ : ∀ n y, τ n y = dilation c (q n * y))
    (hq : Tendsto (fun n => heisDist 1 (q n)) atTop atTop) (G : HorizontalFields k) :
    Tendsto (fun n => pushforward (τ n) ν G) atTop (𝓝 0) := by
  obtain ⟨σ, hσs, hσ1, hrep⟩ := exists_representation ν
  have hpt : ∀ y, Tendsto (fun n => G (τ n y)) atTop (𝓝 0) := by
    intro y
    refine tendsto_apply_of_heisDist_tendsto G ?_
    have h1 : Tendsto (fun n => c * (heisDist 1 (q n) + -heisDist 1 y)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ hq).const_mul_atTop hc
    refine tendsto_atTop_mono (fun n => ?_) h1
    rw [hτ, heisDist_one_dilation_eq hk hc]
    have := heisDist_one_mul_ge hk (q n) y
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h := tendsto_pushforward_of_tendsto_apply hσs hσ1 hrep G hpt
  rwa [integral_inner_eq_zero_of_layerTransform hk hV hσs hσ1 hrep] at h

theorem exists_radius_norm_le [Fact (0 < k)] (G : HorizontalFields k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Heis k, R ≤ heisDist 1 z → ‖G z‖ ≤ ε := by
  have h := (zero_at_infty G).eventually (closedBall_mem_nhds (0 : HorizontalSpace k) hε)
  obtain ⟨K, hK, hKG⟩ := (hasBasis_cocompact).eventually_iff.1 h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (1 : Heis k)
  refine ⟨max (R + 1) 1, lt_max_of_lt_right one_pos, fun z hz => ?_⟩
  have hzK : z ∈ Kᶜ := fun hzK => by
    have h1 := hR hzK
    rw [mem_closedBall, dist_eq_heisDist, heisDist_comm] at h1
    have h2 := le_max_left (R + 1) 1
    linarith
  have h3 := hKG hzK
  rwa [dist_zero_right] at h3

theorem tendsto_pushforward_large_scale (hk : 0 < k) [Fact (0 < k)]
    {ν : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j ν = 0)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0))
    {τ : ℕ → Heis k ≃ₜ Heis k} {q : ℕ → Heis k} (hτ : ∀ n y, τ n y = dilation (s n) (q n * y))
    (G : HorizontalFields k) : Tendsto (fun n => pushforward (τ n) ν G) atTop (𝓝 0) := by
  obtain ⟨σ, hσs, hσ1, hrep⟩ := exists_representation ν
  set m := variationMeasure ν
  have hatom := measure_singleton_eq_zero_of_layerTransform hk hV
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := m.real Set.univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  set ε₁ := ε / (2 * (M + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨R, hR0, hR⟩ := exists_radius_norm_le G hε₁
  set ε₂ := ε / (2 * (‖G‖ + 1))
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨δ, hδ, hball⟩ := exists_measure_closedBall_lt m hatom (ENNReal.ofReal_pos.2 hε₂)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs (δ / R) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsn : (s n)⁻¹ < δ / R := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 (hs0 n))] at h
    exact h
  set B := closedBall (q n)⁻¹ δ
  have hpt : ∀ y, ‖G (τ n y)‖ ≤ ε₁ + B.indicator (fun _ => ‖G‖) y := fun y => by
    by_cases hy : R ≤ heisDist 1 (τ n y)
    · exact (hR _ hy).trans (le_add_of_nonneg_right
        (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _))
    · have hyB : y ∈ B := by
        rw [mem_closedBall, dist_eq_heisDist, heisDist_comm]
        have h1 : heisDist (q n)⁻¹ y = heisDist 1 (q n * y) := by
          rw [← heisDist_mul_left (q n), mul_inv_cancel]
        rw [hτ, heisDist_one_dilation_eq hk (hs0 n)] at hy
        rw [h1]
        have h2 : heisDist 1 (q n * y) < R * (s n)⁻¹ := by
          rw [lt_mul_inv_iff₀ (hs0 n)]
          linarith
        have h3 : R * (s n)⁻¹ < δ := by
          rw [lt_div_iff₀ hR0] at hsn
          linarith
        linarith
      rw [Set.indicator_of_mem hyB]
      exact (norm_zeroAtInfty_apply_le G _).trans (le_add_of_nonneg_left hε₁.le)
  have hint : Integrable (fun y => ε₁ + B.indicator (fun _ => ‖G‖) y) m :=
    (integrable_const _).add ((integrable_const _).indicator measurableSet_closedBall)
  have hval : ∫ y, (ε₁ + B.indicator (fun _ => ‖G‖) y) ∂m = ε₁ * M + m.real B * ‖G‖ := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_closedBall),
      integral_const, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, smul_eq_mul,
      mul_comm]
  have hB : m.real B ≤ ε₂ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal hε₂.le (hball _).le)
  rw [Real.dist_eq, sub_zero, pushforward_apply, hrep]
  calc |∫ x, inner ℝ (σ x) (pullback (τ n) G x) ∂m| ≤
        ∫ y, (ε₁ + B.indicator (fun _ => ‖G‖) y) ∂m := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (ae_of_all _ fun x => abs_nonneg _) hint (ae_of_all _ fun y => ?_))
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (hσ1 y)).trans ?_)
        exact hpt y
    _ = ε₁ * M + m.real B * ‖G‖ := hval
    _ ≤ ε₁ * M + ε₂ * ‖G‖ := by gcongr
    _ < ε / 2 + ε / 2 := by
        have h1 : ε₁ * M < ε / 2 := by
          rw [show ε₁ * M = ε / 2 * (M / (M + 1)) by
            simp only [ε₁]; field_simp]
          exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by positivity)).2 (by linarith))
        have h2 : ε₂ * ‖G‖ < ε / 2 := by
          rw [show ε₂ * ‖G‖ = ε / 2 * (‖G‖ / (‖G‖ + 1)) by
            simp only [ε₂]; field_simp]
          exact mul_lt_of_lt_one_right (half_pos hε)
            ((div_lt_one (by positivity)).2 (by linarith [norm_nonneg G]))
        linarith
    _ = ε := add_halves ε

theorem tendsto_pushforward_orthogonal (hk : 0 < k) [Fact (0 < k)]
    {ν : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j ν = 0)
    {a : ℕ → ℤ} {q : ℕ → Heis k}
    (horth : Tendsto a atTop atBot ∨ Tendsto a atTop atTop ∨
      ((∃ a₀, ∀ n, a n = a₀) ∧ Tendsto (fun n => heisDist 1 (q n)) atTop atTop))
    (G : HorizontalFields k) :
    Tendsto (fun n => pushforward (affineHomeomorph (q n)
      (zpow_ne_zero (a n) (two_ne_zero : (2 : ℝ) ≠ 0))) ν G) atTop (𝓝 0) := by
  rcases horth with ha | ha | ⟨⟨a₀, ha₀⟩, hq⟩
  · exact tendsto_pushforward_small_scale hk hV (fun n => zpow_pos two_pos _)
      (tendsto_two_zpow_of_tendsto_atBot ha) (p := fun n => dilation ((2 : ℝ) ^ (a n)) (q n))
      (fun n y => by rw [affineHomeomorph_apply, dilation_mul]) G
  · refine tendsto_pushforward_large_scale hk hV (fun n => zpow_pos two_pos _) ?_ (q := q)
      (fun n y => affineHomeomorph_apply _ _ _) G
    refine (tendsto_two_zpow_of_tendsto_atBot (tendsto_neg_atTop_atBot.comp ha)).congr
      fun n => ?_
    rw [Function.comp_apply, zpow_neg]
  · exact tendsto_pushforward_far hk hV (zpow_pos two_pos a₀) (q := q)
      (fun n y => by rw [affineHomeomorph_apply, ha₀ n]) hq G

end

end B0197
