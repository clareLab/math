module

public import B0142.Convex.MonotoneAntitone
public import B0142.Coupling.PositivePart
public import B0142.Event.Inequalities
public import B0142.Event.Quantile
public import B0142.OneDim.Intervals

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem likelihood_add_compl (hX : Measurable X) {E : Set Ω} (hE : MeasurableSet E)
    (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X (E.indicator fun _ ↦ (1 : ℝ)) y + likelihood P X (Eᶜ.indicator fun _ ↦ 1) y =
      marginalDensity P X y := by
  unfold likelihood marginalDensity
  have hb : ∀ F : Set Ω, ∀ ω, |F.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun F ω ↦ by
    by_cases h : ω ∈ F <;> simp [h]
  rw [← integral_add
    (integrable_mul_likelihoodRatio (measurable_const.indicator hE).aestronglyMeasurable
      (hb E) hX y)
    (integrable_mul_likelihoodRatio (measurable_const.indicator hE.compl).aestronglyMeasurable
      (hb Eᶜ) hX y)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [← add_mul, Set.indicator_self_add_compl_apply, one_mul]

theorem likelihood_eq_zero_of_integral_eq_zero {E : Set Ω}
    (hE : MeasurableSet E) (h0 : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 0)
    (y : EuclideanSpace ℝ (Fin d)) : likelihood P X (E.indicator fun _ ↦ (1 : ℝ)) y = 0 := by
  have hi : Integrable (E.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator hE
  have hn : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) := fun ω ↦ by
    by_cases h : ω ∈ E <;> simp [h]
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).1 h0
  unfold likelihood
  refine integral_eq_zero_of_ae (hz.mono fun ω hω ↦ ?_)
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, zero_mul]

theorem integral_sq_likelihood_indicator_le (hX : Measurable X) {E : Set Ω}
    (hE : MeasurableSet E) :
    ∫ y, (likelihood P X (E.indicator fun _ ↦ (1 : ℝ)) y -
        (∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * marginalDensity P X y) ^ 2 /
          marginalDensity P X y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      2 ^ 40 * ∫ y, |marginalDensity P X y - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set w : Ω → ℝ := E.indicator fun _ ↦ (1 : ℝ) with hwdef
  set wc : Ω → ℝ := Eᶜ.indicator fun _ ↦ (1 : ℝ) with hwcdef
  set M := likelihood P X w with hMdef
  set Mc := likelihood P X wc with hMcdef
  set S := marginalDensity P X with hSdef
  set p := ∫ ω, w ω ∂P with hpdef
  set D := ∫ y, |S y - 1| ∂γ with hDdef
  have hw : Measurable w := measurable_const.indicator hE
  have hwc : Measurable wc := measurable_const.indicator hE.compl
  have hb : ∀ F : Set Ω, ∀ ω, |F.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun F ω ↦ by
    by_cases h : ω ∈ F <;> simp [h]
  have hn : ∀ F : Set Ω, ∀ ω, 0 ≤ F.indicator (fun _ ↦ (1 : ℝ)) ω := fun F ω ↦ by
    by_cases h : ω ∈ F <;> simp [h]
  have hsum : ∀ y, M y + Mc y = S y := likelihood_add_compl hX hE
  have hpc : ∫ ω, wc ω ∂P = 1 - p := by
    have h := integral_add ((integrable_const (1 : ℝ)).indicator hE)
      ((integrable_const (1 : ℝ)).indicator hE.compl) (μ := P)
    have e : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω + Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun _ ↦ 1 := funext fun ω ↦ Set.indicator_self_add_compl_apply _ _ _
    rw [e] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    linarith
  have hp0 : 0 ≤ p := integral_nonneg (hn E)
  have hpc0 : 0 ≤ ∫ ω, wc ω ∂P := integral_nonneg (hn Eᶜ)
  have hp1 : p ≤ 1 := by linarith
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hM0 : ∀ y, 0 ≤ M y := likelihood_nonneg (hn E)
  have hMc0 : ∀ y, 0 ≤ Mc y := likelihood_nonneg (hn Eᶜ)
  have hMS : ∀ y, M y ≤ S y := fun y ↦ by linarith [hsum y, hMc0 y]
  have hMm : Measurable M := measurable_likelihood hX hw
  have hMcm : Measurable Mc := measurable_likelihood hX hwc
  have hSm : Measurable S := measurable_marginalDensity hX
  have hSint : Integrable S γ := integrable_marginalDensity hX
  have hD0 : 0 ≤ D := integral_nonneg fun y ↦ abs_nonneg _
  have hIm : Measurable fun y ↦ (M y - p * S y) ^ 2 / S y :=
    ((hMm.sub (hSm.const_mul p)).pow_const 2).div hSm
  have hI : Integrable (fun y ↦ (M y - p * S y) ^ 2 / S y) γ := by
    refine hSint.mono' hIm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hSpos y).le)]
    exact sq_sub_mul_div_le (hM0 y) (hMS y) (hSpos y) hp0 hp1
  have hS1 : ∫ y, S y ∂γ = 1 := integral_marginalDensity hX
  rcases le_or_gt 1 D with hD1 | hD1
  · calc ∫ y, (M y - p * S y) ^ 2 / S y ∂γ ≤ ∫ y, S y ∂γ :=
          integral_mono hI hSint fun y ↦ sq_sub_mul_div_le (hM0 y) (hMS y) (hSpos y) hp0 hp1
      _ = 1 := hS1
      _ ≤ D := hD1
      _ ≤ 2 ^ 40 * D := by nlinarith
  rcases hp0.eq_or_lt with hp | hp
  · have hz : ∀ y, M y = 0 := likelihood_eq_zero_of_integral_eq_zero (X := X) hE hp.symm
    have : (fun y ↦ (M y - p * S y) ^ 2 / S y) = fun _ ↦ 0 := by
      funext y
      rw [hz y, ← hp]
      simp
    rw [this, integral_zero]
    positivity
  rcases (sub_nonneg.2 hp1).eq_or_lt with hq | hq
  · have hz : ∀ y, Mc y = 0 := likelihood_eq_zero_of_integral_eq_zero (X := X) hE.compl
      (by rw [hpc]; linarith)
    have : (fun y ↦ (M y - p * S y) ^ 2 / S y) = fun _ ↦ 0 := by
      funext y
      have h1 : M y = S y := by linarith [hsum y, hz y]
      have h2 : p = 1 := by linarith
      rw [h1, h2]
      simp
    rw [this, integral_zero]
    positivity
  have hMpos : ∀ y, 0 < M y := likelihood_pos hX hw (hb E) (hn E) hp
  have hMcpos : ∀ y, 0 < Mc y :=
    likelihood_pos hX hwc (hb Eᶜ) (hn Eᶜ) (by rw [hpc]; linarith)
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := exists_monotone_quantile hMpos
    (continuous_likelihood hX hw (hb E)) (convexOn_log_likelihood hX hw (hb E) (hn E) hMpos)
  obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ := exists_antitone_quantile hMcpos
    (continuous_likelihood hX hwc (hb Eᶜ))
    (convexOn_log_likelihood hX hwc (hb Eᶜ) (hn Eᶜ) hMcpos)
  set μ := gaussianReal 0 1 with hμ
  have hfm : Measurable f := hf2.measurable
  have hgm : Measurable g := hg2.measurable
  have hcoup := lintegral_abs_countermonotone_le (P := γ) (μ := μ) hMm hMcm hf2 hg2 hf5 hg5 1
  simp_rw [hsum] at hcoup
  have hBint : Integrable (fun y ↦ |S y - 1|) γ := (hSint.sub (integrable_const 1)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ |S y - 1|) hBint
    (ae_of_all _ fun _ ↦ abs_nonneg _)] at hcoup
  have hHm : Measurable fun z ↦ |f z + g z - 1| := by fun_prop
  have hint : Integrable (fun z ↦ |f z + g z - 1|) μ := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hcoup.trans_lt ENNReal.ofReal_lt_top
  have hη : ∫ z, |f z + g z - 1| ∂μ ≤ D := by
    rw [← ENNReal.ofReal_le_ofReal_iff hD0,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hcoup
  have hMint : Integrable M γ := integrable_likelihood hX hw (hb E)
  have hfi : Integrable f μ := by
    have h1 : Integrable (fun x : ℝ ↦ x) (μ.map f) := by
      rw [hf5]
      exact (integrable_map_measure aestronglyMeasurable_id hMm.aemeasurable).2 hMint
    exact (integrable_map_measure aestronglyMeasurable_id hfm.aemeasurable).1 h1
  have hfp : ∫ z, f z ∂μ = p := by
    calc ∫ z, f z ∂μ = ∫ x, x ∂(μ.map f) :=
          (integral_map hfm.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂(γ.map M) := by rw [hf5]
      _ = ∫ y, M y ∂γ := integral_map hMm.aemeasurable aestronglyMeasurable_id
      _ = p := integral_likelihood hX hw (hb E)
  have pair := abs_sub_integral_le_of_monotone_antitone hf1 hg1 hf2 hg2 hf3 hg3 hf4 hg4 hfi hint hη
  rw [show ∫ x, f x ∂gaussianReal 0 1 = p from hfp] at pair
  have hpt : ∀ z, (min (f z) 2 - p) ^ 2 ≤
      16 * 60000 ^ 2 * D * (1 + z ^ 2) + 4 * |f z + g z - 1| := by
    intro z
    have hu0 : 0 ≤ 60000 * (√(p * D) + D) * (1 + |z|) :=
      mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sqrt_nonneg _) hD0)) (by positivity)
    have h := sq_min_sub_le (hf1 z).le hp0 hp1 hu0 (le_max_right _ _) (pair z)
    have hu := sq_pair_bound_le (K := 60000) (z := z) hp0 hp1 hD0 hD1.le
    have hmax : max (f z + g z - 1) 0 ≤ |f z + g z - 1| := max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  have hφ : Continuous fun t : ℝ ↦ (min t 2 - p) ^ 2 := by fun_prop
  have hLint : Integrable (fun z ↦ (min (f z) 2 - p) ^ 2) μ := by
    refine Integrable.of_bound (hφ.measurable.comp hfm).aestronglyMeasurable 4
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ min (f z) 2 := le_min (hf1 z).le (by norm_num)
    have h2 : min (f z) 2 ≤ 2 := min_le_right _ _
    nlinarith
  have hRint : Integrable (fun z ↦ 16 * 60000 ^ 2 * D * (1 + z ^ 2) + 4 * |f z + g z - 1|) μ :=
    (((integrable_const 1).add integrable_sq_gaussianReal).const_mul _).add (hint.const_mul 4)
  have hfmin : ∫ z, (min (f z) 2 - p) ^ 2 ∂μ ≤ (32 * 60000 ^ 2 + 4) * D := by
    refine (integral_mono hLint hRint hpt).trans ?_
    have i1 : Integrable (fun x : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
    have i2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := integrable_sq_gaussianReal
    have i3 : Integrable (fun x : ℝ ↦ 16 * 60000 ^ 2 * D * (1 + x ^ 2)) μ :=
      (i1.add i2).const_mul _
    have i4 : Integrable (fun x : ℝ ↦ 4 * |f x + g x - 1|) μ := hint.const_mul 4
    rw [integral_add i3 i4, integral_const_mul, integral_const_mul, integral_add i1 i2,
      integral_sq_gaussianReal]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith
  have hlaw : ∫ y, (min (M y) 2 - p) ^ 2 ∂γ = ∫ z, (min (f z) 2 - p) ^ 2 ∂μ := by
    calc ∫ y, (min (M y) 2 - p) ^ 2 ∂γ = ∫ t, (min t 2 - p) ^ 2 ∂(γ.map M) :=
          (integral_map hMm.aemeasurable hφ.aestronglyMeasurable).symm
      _ = ∫ t, (min t 2 - p) ^ 2 ∂(μ.map f) := by rw [hf5]
      _ = ∫ z, (min (f z) 2 - p) ^ 2 ∂μ := integral_map hfm.aemeasurable hφ.aestronglyMeasurable
  have hAint : Integrable (fun y ↦ (min (M y) 2 - p) ^ 2) γ := by
    refine Integrable.of_bound (hφ.measurable.comp hMm).aestronglyMeasurable 4
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ min (M y) 2 := le_min (hM0 y) (by norm_num)
    have h2 : min (M y) 2 ≤ 2 := min_le_right _ _
    nlinarith
  calc ∫ y, (M y - p * S y) ^ 2 / S y ∂γ
      ≤ ∫ y, (4 * (min (M y) 2 - p) ^ 2 + 4 * |S y - 1|) ∂γ :=
        integral_mono hI ((hAint.const_mul 4).add (hBint.const_mul 4)) fun y ↦
          sq_sub_mul_div_le_min (hM0 y) (hMS y) (hSpos y) hp0 hp1
    _ = 4 * ∫ y, (min (M y) 2 - p) ^ 2 ∂γ + 4 * D := by
        rw [integral_add (hAint.const_mul 4) (hBint.const_mul 4), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 ^ 40 * D := by
        rw [hlaw]
        nlinarith

end B0142
