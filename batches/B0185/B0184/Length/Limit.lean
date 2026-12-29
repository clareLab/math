module

public import B0184.Length.Least

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem scale_large (K : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ScaleAtLeastSixtyFour ε ∧ K < √(logScale ε) := by
  filter_upwards [Alphabet.scale_eventually (max 64 (K ^ 2))] with ε h
  obtain ⟨⟨he, h1, _⟩, hl⟩ := h
  obtain ⟨h64, hk⟩ := max_lt_iff.mp hl
  refine ⟨⟨he, h1, h64.le⟩, ?_⟩
  nlinarith [Real.sqrt_nonneg (logScale ε), Real.sq_sqrt (show 0 ≤ logScale ε by linarith)]

theorem fixed_length (hm : 0 < m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    |rate (erasure ε) m - (M (erasure ε) - ε * log (logScale ε))| ≤ ε * (16 + log m) := by
  filter_upwards [scale_large (log m)] with ε h
  obtain ⟨h, ht⟩ := h
  obtain ⟨hs, hu⟩ := scale_sqrt h
  have he := h.1
  have hr : m * ε ≤ 1 / logScale ε ^ 2 := by
    rw [short_iff h hm]
    nlinarith [Real.sq_sqrt (show 0 ≤ logScale ε by linarith [h.2.2])]
  obtain ⟨hb, hc⟩ := short_bounds h hm hr
  have hd := (le_div_iff₀ he).mp ((le_max_left _ _).trans hb)
  rw [div_le_iff₀ he] at hc
  unfold erasureDeficit deficitRate at hd hc
  have hp := Real.log_nonneg (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)
  rw [abs_le]
  constructor <;> nlinarith

theorem fixed_failure (k : ℕ) {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m : ℕ, 0 < m → m ≤ k →
    erasureDeficit ε m < θ * erasureDeficitLimit ε ∧ Tinf (erasure ε) < rate (erasure ε) m := by
  let t := min θ 1
  have ht0 : 0 < t := lt_min ht one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  filter_upwards [scale_large ((log k + 100) / t)] with ε h m hm hmk
  obtain ⟨h, hs⟩ := h
  have h8 := (scale_sqrt h).1
  have he := h.1
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmk)
  have hk := Real.log_nonneg (Nat.one_le_cast.mpr (hm.trans_le hmk) : (1 : ℝ) ≤ k)
  have hh := (abs_le.mp (uniform_bound h hm)).2
  have hh' : lengthProfile ε m ≤ log k := (min_le_right _ _).trans hlog
  rw [div_lt_iff₀ ht0] at hs
  have hs' := mul_lt_mul_of_pos_left hs (show 0 < √(logScale ε) by linarith)
  rw [← mul_assoc, ← sq, Real.sq_sqrt (show 0 ≤ logScale ε by linarith [h.2.2])] at hs'
  have hu : erasureDeficit ε m < t * erasureDeficitLimit ε := by
    rw [← div_lt_div_iff_of_pos_right he, mul_div_assoc]
    nlinarith only [hh, hh', hs', h8, hk, ht1,
      mul_le_mul_of_nonneg_left (limit_bounds h).1 ht0.le]
  have hv := (deficit_nonneg he h.2.1).trans (single_le he h.2.1 hm)
  have hp : 0 < erasureDeficitLimit ε := pos_of_mul_pos_right (hv.trans_lt hu) ht0.le
  refine ⟨hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le), ?_⟩
  have hi := hu.trans_le (mul_le_of_le_one_left hp.le ht1)
  unfold erasureDeficit erasureDeficitLimit deficitRate deficitLimit at hi
  linarith

theorem tendsto_small {F : ℝ → ℝ} {a C : ℝ}
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, |F ε - a| * logScale ε ≤ C * √(logScale ε)) :
    Tendsto F (𝓝[>] 0) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  filter_upwards [h, scale_large (C / d)] with ε hh ht
  have hl := ht.1.2.2
  have hs := ht.2
  have hp : 0 < logScale ε := by linarith
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ hp.le
  apply hh.trans_lt
  rw [div_lt_iff₀ hd] at hs
  have := mul_lt_mul_of_pos_right hs (Real.sqrt_pos.mpr hp)
  linarith [congrArg (fun z => d * z) (Real.sq_sqrt hp.le)]

theorem least_limit {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) :
    Tendsto (fun ε : ℝ => log (leastLength ε θ : ℝ) / logScale ε) (𝓝[>] 0) (𝓝 θ) := by
  apply tendsto_small (C := 98)
  filter_upwards [scale_large (50 / (1 - θ))] with ε h
  have hp : 0 < logScale ε := by linarith [h.1.2.2]
  have hh := (div_lt_iff₀' (by linarith : 0 < 1 - θ)).mp h.2
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  exact least_bound ht ht' h.1 hh.le

end Length

end B0184
