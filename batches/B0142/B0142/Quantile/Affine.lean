module

public import B0142.Quantile.Basic
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem convexOn_quantile_normalCDF_iff :
    ConvexOn ℝ univ (fun z ↦ quantile ν (normalCDF z)) ↔
      ∀ z₁ z₂ s₁ s₂ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → normalCDF z₁ ≤ cdf ν s₁ →
        normalCDF z₂ ≤ cdf ν s₂ → normalCDF (a * z₁ + b * z₂) ≤ cdf ν (a * s₁ + b * s₂) := by
  constructor
  · intro h z₁ z₂ s₁ s₂ a b ha hb hab h₁ h₂
    have q₁ := (quantile_le_iff (ν := ν) (normalCDF_mem_Ioo z₁) s₁).2 h₁
    have q₂ := (quantile_le_iff (ν := ν) (normalCDF_mem_Ioo z₂) s₂).2 h₂
    have hc := h.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [← quantile_le_iff (normalCDF_mem_Ioo _)]
    refine hc.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left q₁ ha, mul_le_mul_of_nonneg_left q₂ hb]
  · intro h
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [quantile_le_iff (normalCDF_mem_Ioo _)]
    exact h z₁ z₂ _ _ a b ha hb hab (le_cdf_quantile (normalCDF_mem_Ioo z₁))
      (le_cdf_quantile (normalCDF_mem_Ioo z₂))

theorem cdf_map_affine {α : ℝ} (hα : 0 < α) (β s : ℝ) :
    cdf (ν.map fun x ↦ α * x + β) s = cdf ν ((s - β) / α) := by
  have hm : Measurable fun x : ℝ ↦ α * x + β := by fun_prop
  have : IsProbabilityMeasure (ν.map fun x ↦ α * x + β) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hα]
  constructor <;> intro h <;> linarith

theorem convexOn_quantile_normalCDF_map_affine {α : ℝ} (hα : 0 < α) (β : ℝ)
    (h : ConvexOn ℝ univ (fun z ↦ quantile ν (normalCDF z))) :
    ConvexOn ℝ univ (fun z ↦ quantile (ν.map fun x ↦ α * x + β) (normalCDF z)) := by
  have hm : Measurable fun x : ℝ ↦ α * x + β := by fun_prop
  have : IsProbabilityMeasure (ν.map fun x ↦ α * x + β) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [convexOn_quantile_normalCDF_iff] at h ⊢
  intro z₁ z₂ s₁ s₂ a b ha hb hab h₁ h₂
  rw [cdf_map_affine hα] at h₁ h₂ ⊢
  have hβ : β = a * β + b * β := by linear_combination (-β) * hab
  have e : (a * s₁ + b * s₂ - β) / α = a * ((s₁ - β) / α) + b * ((s₂ - β) / α) := by
    calc (a * s₁ + b * s₂ - β) / α = (a * s₁ + b * s₂ - (a * β + b * β)) / α := by rw [← hβ]
      _ = a * ((s₁ - β) / α) + b * ((s₂ - β) / α) := by ring
  rw [e]
  exact h z₁ z₂ _ _ a b ha hb hab h₁ h₂

theorem measureReal_Iio_le_iff (hc : Continuous fun z ↦ quantile ν (normalCDF z)) (u w : ℝ) :
    ν.real (Iio u) ≤ normalCDF w ↔ u ≤ quantile ν (normalCDF w) := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto w).eventually (gt_mem_nhds hlt))
    have hw' : quantile ν (normalCDF (w + ε / 2)) < u :=
      hball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    have h1 : normalCDF (w + ε / 2) ≤ cdf ν (quantile ν (normalCDF (w + ε / 2))) :=
      le_cdf_quantile (normalCDF_mem_Ioo _)
    have h2 : cdf ν (quantile ν (normalCDF (w + ε / 2))) ≤ ν.real (Iio u) := by
      rw [cdf_eq_real]
      exact measureReal_mono (Iic_subset_Iio.2 hw')
    have h3 : normalCDF w < normalCDF (w + ε / 2) := strictMono_normalCDF (by linarith)
    linarith
  · intro h
    have hx : ∀ x < u, cdf ν x ≤ normalCDF w := fun x hx ↦ by
      by_contra hcon
      push Not at hcon
      have := (quantile_le_iff (ν := ν) (normalCDF_mem_Ioo w) x).2 hcon.le
      linarith
    have hU : Iio u = ⋃ n : ℕ, Iic (u - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun n : ℕ ↦ Iic (u - 1 / ((n : ℝ) + 1)) := by
      intro n m hnm
      refine Iic_subset_Iic.2 ?_
      have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
      linarith
    rw [measureReal_def, hU, hmono.measure_iUnion]
    refine ENNReal.toReal_le_of_le_ofReal (normalCDF_nonneg w) (iSup_le fun n ↦ ?_)
    rw [← ofReal_cdf]
    refine ENNReal.ofReal_le_ofReal (hx _ ?_)
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem quantile_map_neg (hc : Continuous fun z ↦ quantile ν (normalCDF z)) (z : ℝ) :
    quantile (ν.map fun x ↦ -x) (normalCDF z) = -quantile ν (normalCDF (-z)) := by
  have : IsProbabilityMeasure (ν.map fun x ↦ -x) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hF : ∀ s, cdf (ν.map fun x ↦ -x) s = 1 - ν.real (Iio (-s)) := by
    intro s
    have hset : (fun x : ℝ ↦ -x) ⁻¹' Iic s = (Iio (-s))ᶜ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Iio, not_lt]
      constructor <;> intro h <;> linarith
    rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, hset,
      ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iio]
  have key : ∀ s, quantile (ν.map fun x ↦ -x) (normalCDF z) ≤ s ↔
      -quantile ν (normalCDF (-z)) ≤ s := by
    intro s
    rw [quantile_le_iff (normalCDF_mem_Ioo z), hF, neg_le, ← measureReal_Iio_le_iff hc,
      normalCDF_neg]
    constructor <;> intro h <;> linarith
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

theorem eq_map_affine_of_convexOn_quantile
    (h₁ : ConvexOn ℝ univ (fun z ↦ quantile ν (normalCDF z)))
    (h₂ : ConvexOn ℝ univ (fun z ↦ quantile (ν.map fun x ↦ -x) (normalCDF z))) :
    ∃ α β : ℝ, 0 ≤ α ∧ ν = (gaussianReal 0 1).map fun z ↦ α * z + β := by
  set Q := fun z ↦ quantile ν (normalCDF z) with hQ
  have hc : Continuous Q := continuousOn_univ.1 (h₁.continuousOn isOpen_univ)
  have hneg : ∀ z, quantile (ν.map fun x ↦ -x) (normalCDF z) = -Q (-z) :=
    quantile_map_neg hc
  have hcc : ConcaveOn ℝ univ Q := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := h₂.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [hneg, hneg, hneg, neg_neg, neg_neg] at h
    have e : -(a * -x + b * -y) = a * x + b * y := by ring
    rw [e] at h
    linarith
  have haff : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      Q (a * x + b * y) = a * Q x + b * Q y := by
    intro x y a b ha hb hab
    have h3 := h₁.2 (mem_univ x) (mem_univ y) ha hb hab
    have h4 := hcc.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h3 h4
    exact le_antisymm h3 h4
  have hlin : ∀ z, Q z = Q 0 + z * (Q 1 - Q 0) := by
    intro z
    rcases le_or_gt z 0 with hz | hz
    · have h1z : 0 < 1 - z := by linarith
      have h := haff z 1 (1 / (1 - z)) (-z / (1 - z)) (by positivity)
        (div_nonneg (by linarith) h1z.le) (by field_simp; ring)
      have e : 1 / (1 - z) * z + -z / (1 - z) * 1 = 0 := by field_simp; ring
      rw [e] at h
      have h2 : (1 - z) * Q 0 = Q z - z * Q 1 := by
        rw [h]
        field_simp
        ring
      linarith
    · rcases le_or_gt z 1 with hz1 | hz1
      · have h := haff 1 0 z (1 - z) hz.le (by linarith) (by ring)
        have e : z * 1 + (1 - z) * 0 = z := by ring
        rw [e] at h
        linarith
      · have hz0 : 0 < z := by linarith
        have hle : 1 / z ≤ 1 := by
          rw [div_le_one hz0]
          exact hz1.le
        have h := haff z 0 (1 / z) (1 - 1 / z) (by positivity) (by linarith) (by ring)
        have e : 1 / z * z + (1 - 1 / z) * 0 = 1 := by field_simp; ring
        rw [e] at h
        have h2 : z * Q 1 = Q z + (z - 1) * Q 0 := by
          rw [h]
          field_simp
        linarith
  refine ⟨Q 1 - Q 0, Q 0, sub_nonneg.2 (monotone_quantile_normalCDF zero_le_one), ?_⟩
  calc ν = (gaussianReal 0 1).map Q := (map_quantile_normalCDF (ν := ν)).symm
    _ = (gaussianReal 0 1).map fun z ↦ (Q 1 - Q 0) * z + Q 0 := by
        congr 1
        funext z
        rw [hlin z]
        ring

end B0142
