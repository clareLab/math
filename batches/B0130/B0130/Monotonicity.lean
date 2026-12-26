module

public import B0130.OneDimensional
public import B0130.Statements.Main

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem measurableSet_Icc_union_Iic (t : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} :=
  measurableSet_coord (measurableSet_Icc.union measurableSet_Iic)

theorem stdGaussian_real_halfSpace_eq_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    (γ[1]).real (halfSpace e₀ 0) =
      (γ[1]).real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} := by
  rw [stdGaussian_real_halfSpace_single, stdGaussian_real_Icc_union_Iic ht]

theorem tendsto_deficit_div_Icc_union_Iic {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ (noiseStability r (halfSpace e₀ 0) -
      noiseStability r {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}) / r)
      (𝓝[>] 0) (𝓝 (4 * phi t * (phi 0 - phi t))) := by
  rw [← barycentreDeficit_Icc_union_Iic ht]
  exact tendsto_deficit_div (measurableSet_Icc_union_Iic t)
    (stdGaussian_real_halfSpace_eq_Icc_union_Iic ht)

theorem deficit_Icc_union_Iic_ge {t : ℝ} (ht : 2 ≤ t) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * phi t) :
    r * phi t / 2 ≤ noiseStability r (halfSpace e₀ 0) -
      noiseStability r {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} := by
  have ht0 : 0 < t := by linarith
  have hr1 : r ≤ 1 := by linarith [phi_le t, phi_zero_le_half]
  have hlow := (abs_le.1 (abs_deficit_sub_le (measurableSet_Icc_union_Iic t)
    (stdGaussian_real_halfSpace_eq_Icc_union_Iic ht0) hr0 hr1)).1
  rw [barycentreDeficit_Icc_union_Iic ht0, stdGaussian_real_Icc_union_Iic ht0] at hlow
  have hε := (barycentreDeficit_mem_Icc ht).1
  nlinarith [mul_le_mul_of_nonneg_left hε hr0, mul_le_mul_of_nonneg_left hr hr0]

theorem eventually_deficit_div_gt {k : ℝ → ℝ} (hk : ∀ᶠ r in 𝓝[>] 0, 0 < k r)
    (hK : k =O[𝓝[>] 0] fun r ↦ r) (C : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ t in atTop, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      C * (noiseStability ρ (halfSpace e₀ 0) -
          noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}) / k ρ <
        (noiseStability r (halfSpace e₀ 0) -
          noiseStability r {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}) / k r := by
  obtain ⟨K, hKpos, hK⟩ := hK.exists_pos
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop (8 * |C / k ρ| * K)] with t ht2 htM
  have ht0 : 0 < t := by linarith
  have hφ := phi_pos t
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (2 * phi t) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hk, hK.bound, hs] with r hkr hkrK hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hkr, abs_of_pos hr.1] at hkrK
  have hΔr := deficit_Icc_union_Iic_ge ht2 hr.1.le hr.2.le
  have hΔρ := deficit_Icc_union_Iic_le ht0 hρ0.le hρ1.le
  have hmills := gaussianReal_real_Ioi_le ht0
  set A := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}
  have hΔρ0 : 0 ≤ noiseStability ρ (halfSpace e₀ 0) - noiseStability ρ A := by
    have := borell_noise_stability (measurableSet_Icc_union_Iic t) norm_single_zero
      (stdGaussian_real_halfSpace_eq_Icc_union_Iic ht0) ⟨hρ0.le, hρ1⟩
    linarith
  set Δρ := noiseStability ρ (halfSpace e₀ 0) - noiseStability ρ A
  set Δr := noiseStability r (halfSpace e₀ 0) - noiseStability r A
  set M := |C / k ρ|
  have hM : 0 ≤ M := abs_nonneg _
  have e1 : C * Δρ / k ρ ≤ M * (4 * (phi t / t)) := by
    calc C * Δρ / k ρ = C / k ρ * Δρ := by ring
      _ ≤ M * Δρ := mul_le_mul_of_nonneg_right (le_abs_self _) hΔρ0
      _ ≤ M * (4 * (phi t / t)) := mul_le_mul_of_nonneg_left (by linarith) hM
  have e2 : M * (4 * (phi t / t)) < phi t / (2 * K) := by
    rw [show M * (4 * (phi t / t)) = 4 * M * phi t / t by ring,
      div_lt_div_iff₀ ht0 (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right htM hφ]
  have e3 : phi t / (2 * K) ≤ Δr / k r := by
    rw [div_le_div_iff₀ (by positivity) hkr]
    nlinarith [mul_le_mul_of_nonneg_left hkrK hφ.le,
      mul_le_mul_of_nonneg_left hΔr (by linarith : (0 : ℝ) ≤ 2 * K)]
  exact lt_of_le_of_lt e1 (lt_of_lt_of_le e2 e3)

theorem eventually_not_monotoneOn_deficit_div {k : ℝ → ℝ}
    (hk : Tendsto (fun ρ ↦ k ρ / ρ) (𝓝[>] 0) (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ¬ MonotoneOn (fun ρ ↦ (noiseStability ρ (halfSpace e₀ 0) -
      noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}) / k ρ)
      (Ioo 0 δ) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), k r / r ∈ Ioo (1 / 2 : ℝ) 2 :=
    hk (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hbd : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 0 < k r ∧ k r ≤ 2 * r := by
    filter_upwards [hev, self_mem_nhdsWithin] with r h hr
    have hr0 : 0 < r := hr
    have h1 := h.1
    have h2 := h.2
    rw [lt_div_iff₀ hr0] at h1
    rw [div_lt_iff₀ hr0] at h2
    exact ⟨hr0, by linarith, h2.le⟩
  have hO : k =O[𝓝[>] 0] fun r ↦ r := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hbd] with r h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.2.1, abs_of_pos h.1]
    exact h.2.2
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ ρ < min δ 1 := exists_between (lt_min hδ one_pos)
  have hρδ := hρ.trans_le (min_le_left _ _)
  have hρ1 := hρ.trans_le (min_le_right _ _)
  filter_upwards [eventually_deficit_div_gt (hbd.mono fun r h ↦ h.2.1) hO 1 hρ0 hρ1] with t ht hm
  obtain ⟨r, hr, hr0, hrρ⟩ := (ht.and (Ioo_mem_nhdsGT hρ0)).exists
  rw [one_mul] at hr
  exact absurd hr (not_lt.2 (hm ⟨hr0, hrρ.trans hρδ⟩ ⟨hρ0, hρδ⟩ hrρ.le))

theorem borell_deficit_monotonicity_failure : Statements.BorellDeficitMonotonicityFailure := by
  unfold Statements.BorellDeficitMonotonicityFailure
  intro γ H A Δ φ
  exact ⟨fun t ht ↦ ⟨measurableSet_Icc_union_Iic t, stdGaussian_real_Icc_union_Iic ht,
      tendsto_deficit_div_Icc_union_Iic ht, fun ρ h0 h1 ↦ deficit_Icc_union_Iic_le ht h0 h1.le⟩,
    fun k hk hK C ρ h0 h1 _ ↦ eventually_deficit_div_gt hk hK C h0 h1,
    fun k hk δ hδ ↦ eventually_not_monotoneOn_deficit_div hk hδ⟩

end B0130
