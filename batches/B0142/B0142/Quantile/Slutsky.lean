module

public import B0142.Quantile.Limit

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {X Y : ∀ k, Ω k → ℝ}

theorem measureReal_lt_le_add_of_close {k : ℕ} {a b ε : ℝ} (hab : a + ε ≤ b) :
    (P k).real {ω | Y k ω < a} ≤
      (P k).real {ω | X k ω ≤ b} + (P k).real {ω | ε ≤ |X k ω - Y k ω|} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra h
  push Not at h
  have := (abs_lt.1 h.2).2
  linarith [h.1]

theorem measureReal_le_le_add_of_close {k : ℕ} {a b ε : ℝ} (hab : a + ε ≤ b) :
    (P k).real {ω | X k ω ≤ a} ≤
      (P k).real {ω | Y k ω ≤ b} + (P k).real {ω | ε ≤ |X k ω - Y k ω|} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra h
  push Not at h
  have := (abs_lt.1 h.2).1
  linarith [h.1]

theorem convexOn_quantile_normalCDF_of_close (hX : ∀ k, Measurable (X k))
    (hY : ∀ k, Measurable (Y k)) {ν : ProbabilityMeasure ℝ}
    {νs : ℕ → ProbabilityMeasure ℝ} (hνs : ∀ k, (νs k : Measure ℝ) = (P k).map (Y k))
    (hlim : Tendsto νs atTop (𝓝 ν))
    (hcq : ∀ᶠ k in atTop, ConvexOn ℝ univ (fun z ↦ quantile ((P k).map (X k)) (normalCDF z)))
    (hclose : ∀ ε > 0, Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω - Y k ω|}) atTop (𝓝 0)) :
    ConvexOn ℝ univ (fun z ↦ quantile (ν : Measure ℝ) (normalCDF z)) := by
  have hcdfX : ∀ k s, cdf ((P k).map (X k)) s = (P k).real {ω | X k ω ≤ s} := fun k s ↦ by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply (hX k) measurableSet_Iic]
    rfl
  have hmapY : ∀ k (A : Set ℝ), MeasurableSet A → (νs k : Measure ℝ) A = P k (Y k ⁻¹' A) :=
    fun k A hA ↦ by rw [hνs, Measure.map_apply (hY k) hA]
  rw [convexOn_quantile_normalCDF_iff]
  intro z₁ z₂ s₁ s₂ a b ha hb hab h₁ h₂
  have ev : ∀ ε > 0, ∀ {z s : ℝ}, normalCDF z ≤ cdf (ν : Measure ℝ) s →
      ∀ᶠ k in atTop, normalCDF (z - ε) ≤ cdf ((P k).map (X k)) (s + ε) := by
    intro ε hε z s hzs
    set δ := normalCDF z - normalCDF (z - ε) with hδ
    have hδ0 : 0 < δ := sub_pos.2 (strictMono_normalCDF (by linarith))
    have hlow : 0 ≤ normalCDF z - δ / 2 := by
      have := (normalCDF_pos (z - ε)).le
      linarith
    have h1 : ENNReal.ofReal (normalCDF z - δ / 2) < (ν : Measure ℝ) (Iio (s + ε / 2)) := by
      calc ENNReal.ofReal (normalCDF z - δ / 2) < ENNReal.ofReal (normalCDF z) :=
            (ENNReal.ofReal_lt_ofReal_iff (normalCDF_pos z)).2 (by linarith)
        _ ≤ ENNReal.ofReal (cdf (ν : Measure ℝ) s) := ENNReal.ofReal_le_ofReal hzs
        _ = (ν : Measure ℝ) (Iic s) := ofReal_cdf _ s
        _ ≤ (ν : Measure ℝ) (Iio (s + ε / 2)) := measure_mono (Iic_subset_Iio.2 (by linarith))
    have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
      (isOpen_Iio (a := s + ε / 2))
    have hc := (hclose (ε / 2) (by positivity)).eventually (gt_mem_nhds (half_pos hδ0))
    filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le h2), hc] with k hk hk'
    rw [hmapY k _ measurableSet_Iio] at hk
    have hk2 : normalCDF z - δ / 2 < (P k).real {ω | Y k ω < s + ε / 2} := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_lt_iff_lt_toReal hlow (measure_ne_top _ _)).1 hk
    have h3 := measureReal_lt_le_add_of_close (P := P) (X := X) (Y := Y) (k := k)
      (a := s + ε / 2) (b := s + ε)
      (ε := ε / 2) (by linarith)
    rw [hcdfX]
    linarith
  have step : ∀ ε > 0, normalCDF (a * z₁ + b * z₂ - ε) ≤
      cdf (ν : Measure ℝ) (a * s₁ + b * s₂ + 2 * ε) := by
    intro ε hε
    set x := a * z₁ + b * z₂
    set r := a * s₁ + b * s₂
    by_contra hcon
    push Not at hcon
    set gap := normalCDF (x - ε) - cdf (ν : Measure ℝ) (r + 2 * ε) with hgap
    have hgap0 : 0 < gap := sub_pos.2 hcon
    have h4 : (ν : Measure ℝ) (Iic (r + 2 * ε)) <
        ENNReal.ofReal (cdf (ν : Measure ℝ) (r + 2 * ε) + gap / 2) := by
      rw [← ofReal_cdf]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [cdf_nonneg (ν : Measure ℝ) (r + 2 * ε)])).2
        (by linarith)
    have hlim2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
      (isClosed_Iic (a := r + 2 * ε))
    have hc := (hclose ε hε).eventually (gt_mem_nhds (half_pos hgap0))
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := ((ev ε hε h₁).and ((ev ε hε h₂).and
      ((eventually_lt_of_limsup_lt (hlim2.trans_lt h4)).and (hcq.and hc)))).exists
    have hk := (convexOn_quantile_normalCDF_iff.1 hk4) (z₁ - ε) (z₂ - ε) (s₁ + ε) (s₂ + ε) a b
      ha hb hab hk1 hk2
    have e1 : a * (z₁ - ε) + b * (z₂ - ε) = x - ε := by linear_combination (-ε) * hab
    have e2 : a * (s₁ + ε) + b * (s₂ + ε) = r + ε := by linear_combination ε * hab
    rw [e1, e2, hcdfX] at hk
    rw [hmapY k _ measurableSet_Iic] at hk3
    have hk3' : (P k).real {ω | Y k ω ≤ r + 2 * ε} < cdf (ν : Measure ℝ) (r + 2 * ε) + gap / 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hk3
    have h5 := measureReal_le_le_add_of_close (P := P) (X := X) (Y := Y) (k := k)
      (a := r + ε) (b := r + 2 * ε)
      (ε := ε) (by linarith)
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
  have hr : Tendsto (fun ε ↦ cdf (ν : Measure ℝ) (r + 2 * ε)) (𝓝[>] 0)
      (𝓝 (cdf (ν : Measure ℝ) r)) := by
    have h := ((cdf (ν : Measure ℝ)).right_continuous r).tendsto
    refine h.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ r + 2 * ε) (𝓝 0) (𝓝 (r + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_id.const_mul 2)
      rw [mul_zero, add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [mem_Ici]
      have : (0 : ℝ) < ε := hε
      linarith
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact step ε hε

end B0142
