module

public import B0142.Quantile.Affine
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem convexOn_quantile_normalCDF_of_tendsto {ν : ProbabilityMeasure ℝ}
    {νs : ℕ → ProbabilityMeasure ℝ} (hlim : Tendsto νs atTop (𝓝 ν))
    (h : ∀ k, ConvexOn ℝ univ (fun z ↦ quantile (νs k : Measure ℝ) (normalCDF z))) :
    ConvexOn ℝ univ (fun z ↦ quantile (ν : Measure ℝ) (normalCDF z)) := by
  have hk := fun k ↦ (convexOn_quantile_normalCDF_iff (ν := (νs k : Measure ℝ))).1 (h k)
  rw [convexOn_quantile_normalCDF_iff]
  intro z₁ z₂ s₁ s₂ a b ha hb hab h₁ h₂
  have step : ∀ ε > 0, normalCDF (a * z₁ + b * z₂ - ε) ≤
      cdf (ν : Measure ℝ) (a * s₁ + b * s₂ + ε) := by
    intro ε hε
    have ev : ∀ {z s : ℝ}, normalCDF z ≤ cdf (ν : Measure ℝ) s →
        ∀ᶠ k in atTop, normalCDF (z - ε) ≤ cdf (νs k : Measure ℝ) (s + ε) := by
      intro z s hzs
      have h1 : ENNReal.ofReal (normalCDF (z - ε)) < (ν : Measure ℝ) (Iio (s + ε)) := by
        calc ENNReal.ofReal (normalCDF (z - ε)) < ENNReal.ofReal (normalCDF z) :=
              (ENNReal.ofReal_lt_ofReal_iff (normalCDF_pos z)).2
                (strictMono_normalCDF (by linarith))
          _ ≤ ENNReal.ofReal (cdf (ν : Measure ℝ) s) := ENNReal.ofReal_le_ofReal hzs
          _ = (ν : Measure ℝ) (Iic s) := ofReal_cdf _ s
          _ ≤ (ν : Measure ℝ) (Iio (s + ε)) := measure_mono (Iic_subset_Iio.2 (by linarith))
      have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
        (isOpen_Iio (a := s + ε))
      filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le h2)] with k hk'
      have h3 : (νs k : Measure ℝ) (Iio (s + ε)) ≤ (νs k : Measure ℝ) (Iic (s + ε)) :=
        measure_mono Iio_subset_Iic_self
      rw [← ofReal_cdf] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ _)).1 (hk'.le.trans h3)
    have hlim2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isClosed_Iic (a := a * s₁ + b * s₂ + ε))
    by_contra hcon
    push Not at hcon
    have h4 : (ν : Measure ℝ) (Iic (a * s₁ + b * s₂ + ε)) <
        ENNReal.ofReal (normalCDF (a * z₁ + b * z₂ - ε)) := by
      rw [← ofReal_cdf]
      exact (ENNReal.ofReal_lt_ofReal_iff (normalCDF_pos _)).2 hcon
    obtain ⟨k, hk1, hk2, hk3⟩ :=
      ((ev h₁).and ((ev h₂).and (eventually_lt_of_limsup_lt (hlim2.trans_lt h4)))).exists
    have h5 := hk k (z₁ - ε) (z₂ - ε) (s₁ + ε) (s₂ + ε) a b ha hb hab hk1 hk2
    have e1 : a * (z₁ - ε) + b * (z₂ - ε) = a * z₁ + b * z₂ - ε := by
      linear_combination (-ε) * hab
    have e2 : a * (s₁ + ε) + b * (s₂ + ε) = a * s₁ + b * s₂ + ε := by
      linear_combination ε * hab
    rw [e1, e2] at h5
    rw [← ofReal_cdf] at hk3
    have := (ENNReal.ofReal_lt_ofReal_iff (normalCDF_pos _)).1 hk3
    linarith
  set x := a * z₁ + b * z₂
  set r := a * s₁ + b * s₂
  have hl : Tendsto (fun ε ↦ normalCDF (x - ε)) (𝓝[>] 0) (𝓝 (normalCDF x)) := by
    have h := continuous_normalCDF.tendsto x
    refine h.comp ?_
    have : Tendsto (fun ε : ℝ ↦ x - ε) (𝓝 0) (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hr : Tendsto (fun ε ↦ cdf (ν : Measure ℝ) (r + ε)) (𝓝[>] 0)
      (𝓝 (cdf (ν : Measure ℝ) r)) := by
    have h := ((cdf (ν : Measure ℝ)).right_continuous r).tendsto
    refine h.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ r + ε) (𝓝 0) (𝓝 (r + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_Ici]
      have : (0 : ℝ) < ε := hε
      linarith
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact step ε hε

end B0142
