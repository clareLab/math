module

public import B0142.Coupling.Comonotone
public import B0142.Detection.Conditional
public import B0142.Event.Quantile

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem integrable_and_integral_of_map_eq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {L : E → ℝ} {f : ℝ → ℝ} (hL : Measurable L) (hf : Measurable f)
    (hmap : (gaussianReal 0 1).map f = ν.map L) (hLi : Integrable L ν) :
    Integrable f (gaussianReal 0 1) ∧ ∫ z, f z ∂gaussianReal 0 1 = ∫ y, L y ∂ν := by
  have h1 : Integrable (fun x : ℝ ↦ x) ((gaussianReal 0 1).map f) := by
    rw [hmap]
    exact (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).2 hLi
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).1 h1, ?_⟩
  have k₁ := integral_map (μ := gaussianReal 0 1) hf.aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  have k₂ := integral_map (μ := ν) hL.aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  simp only [id_eq] at k₁ k₂
  rw [← k₁, hmap, k₂]

theorem map_div_two_eq {E : Type*} [MeasurableSpace E] {ν : Measure E} {L : E → ℝ}
    {f : ℝ → ℝ} (hL : Measurable L) (hf : Measurable f)
    (hmap : (gaussianReal 0 1).map f = ν.map L) :
    (gaussianReal 0 1).map (fun z ↦ f z / 2) = ν.map (fun y ↦ L y / 2) := by
  rw [show (fun z ↦ f z / 2) = (fun x : ℝ ↦ x / 2) ∘ f from rfl,
    ← Measure.map_map (measurable_id'.div_const 2) hf, hmap,
    Measure.map_map (measurable_id'.div_const 2) hL]
  rfl

theorem integral_abs_le_of_lintegral_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {ν : Measure E} {μ : Measure F} {u : E → ℝ} {w : F → ℝ} (hu : Integrable u ν)
    (hw : Integrable w μ)
    (h : ∫⁻ y, ENNReal.ofReal |u y| ∂ν ≤ ∫⁻ z, ENNReal.ofReal |w z| ∂μ) :
    ∫ y, |u y| ∂ν ≤ ∫ z, |w z| ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hu.abs (ae_of_all _ fun _ ↦ abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hw.abs (ae_of_all _ fun _ ↦ abs_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).1 h

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin 2} {X G : Ω → EuclideanSpace ℝ (Fin d)}

theorem marginalDensity_eq_likelihood (Q : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    marginalDensity Q X = likelihood Q X (fun _ ↦ 1) := by
  ext y
  simp [marginalDensity, likelihood]

theorem marginalDensity_pos_logConvex (hX : Measurable X) {Q : Measure Ω}
    [IsProbabilityMeasure Q] :
    (∀ y, 0 < marginalDensity Q X y) ∧ Continuous (marginalDensity Q X) ∧
      ConvexOn ℝ univ (fun y ↦ log (marginalDensity Q X y)) ∧
      Integrable (marginalDensity Q X) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ y, marginalDensity Q X y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  have hpos : ∀ y, 0 < marginalDensity Q X y := marginalDensity_pos hX
  have hC : ∀ ω : Ω, |(fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun _ ↦ by simp
  refine ⟨hpos, ?_, ?_, integrable_marginalDensity hX, integral_marginalDensity hX⟩
  · rw [marginalDensity_eq_likelihood]
    exact continuous_likelihood hX measurable_const hC
  · rw [marginalDensity_eq_likelihood]
    refine convexOn_log_likelihood hX measurable_const hC (fun _ ↦ zero_le_one) fun y ↦ ?_
    rw [← marginalDensity_eq_likelihood]
    exact hpos y

theorem totalVariation_withDensity_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : Measurable S)
    (hS0 : ∀ y, 0 ≤ S y) (hSi : Integrable S ν) :
    totalVariation (ν.withDensity fun y ↦ ENNReal.ofReal (S y)) ν =
      (∫ y, |S y - 1| ∂ν) / 2 := by
  have hint : Integrable (fun y ↦ ENNReal.ofReal (S y)) ν := by
    refine ⟨hS.ennreal_ofReal.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_self]
    rw [← ofReal_integral_eq_lintegral_ofReal hSi (ae_of_all _ hS0)]
    exact ENNReal.ofReal_lt_top
  unfold totalVariation
  rw [tvDist_withDensity_self_eq_integral hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hS0 y), abs_sub_comm]

theorem detection_reduction (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (h0 : P (B ⁻¹' {0}) = 2⁻¹) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) {a : ℝ}
    (hTV : totalVariation ((cond P (B ⁻¹' {0})).map (X + G)) ((cond P (B ⁻¹' {1})).map (X + G)) =
      2 * cdf (gaussianReal 0 1) a - 1) :
    ∃ f g : ℝ → ℝ, (∀ z, 0 < f z) ∧ (∀ z, 0 < g z) ∧ Monotone f ∧ Antitone g ∧
      ConvexOn ℝ univ (fun z ↦ log (f z)) ∧ ConvexOn ℝ univ (fun z ↦ log (g z)) ∧
      Integrable f (gaussianReal 0 1) ∧ Integrable g (gaussianReal 0 1) ∧
      ∫ z, f z ∂gaussianReal 0 1 = 1 ∧ ∫ z, g z ∂gaussianReal 0 1 = 1 ∧
      2 * normalCDF a - 1 ≤ (∫ z, |f z - g z| ∂gaussianReal 0 1) / 2 ∧
      (∫ z, |(f z + g z) / 2 - 1| ∂gaussianReal 0 1) / 2 ≤
        totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hs0 : MeasurableSet (B ⁻¹' {0}) := hB (measurableSet_singleton 0)
  have h1 : P (B ⁻¹' {1}) = 2⁻¹ := by
    rw [preimage_one_eq_compl, prob_compl_eq_one_sub hs0, h0, ENNReal.one_sub_inv_two]
  have hn0 : P (B ⁻¹' {0}) ≠ 0 := by rw [h0]; simp
  have hn1 : P (B ⁻¹' {1}) ≠ 0 := by rw [h1]; simp
  have := cond_isProbabilityMeasure (μ := P) hn0
  have := cond_isProbabilityMeasure (μ := P) hn1
  obtain ⟨p₀, c₀, v₀, i₀, e₀⟩ := marginalDensity_pos_logConvex (Q := cond P (B ⁻¹' {0})) hX
  obtain ⟨p₁, c₁, v₁, i₁, e₁⟩ := marginalDensity_pos_logConvex (Q := cond P (B ⁻¹' {1})) hX
  obtain ⟨f, hf0, hfm, -, hfl, hfmap⟩ := exists_monotone_quantile p₀ c₀ v₀
  obtain ⟨g, hg0, hga, -, hgl, hgmap⟩ := exists_antitone_quantile p₁ c₁ v₁
  obtain ⟨hfi, hf1⟩ := integrable_and_integral_of_map_eq c₀.measurable hfm.measurable hfmap i₀
  obtain ⟨hgi, hg1⟩ := integrable_and_integral_of_map_eq c₁.measurable hga.measurable hgmap i₁
  rw [e₀] at hf1
  rw [e₁] at hg1
  set L₀ := marginalDensity (cond P (B ⁻¹' {0})) X with hL₀
  set L₁ := marginalDensity (cond P (B ⁻¹' {1})) X with hL₁
  refine ⟨f, g, hf0, hg0, hfm, hga, hfl, hgl, hfi, hgi, hf1, hg1, ?_, ?_⟩
  · have htv : totalVariation ((cond P (B ⁻¹' {0})).map (X + G))
        ((cond P (B ⁻¹' {1})).map (X + G)) =
        (∫ y, |L₀ y - L₁ y| ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / 2 := by
      unfold totalVariation
      rw [cond_map_add_eq hB hX hG hGlaw hind 0 hn0, cond_map_add_eq hB hX hG hGlaw hind 1 hn1,
        tvDist_withDensity_ofReal c₀.measurable c₁.measurable p₀ p₁ i₀ i₁]
    rw [htv, cdf_gaussianReal_zero_one] at hTV
    have hneg : (gaussianReal 0 1).map (fun z ↦ -g z) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun y ↦ -L₁ y) := by
      rw [map_neg_eq hga.measurable, hgmap, ← map_neg_eq c₁.measurable]
    have hc := lintegral_abs_comonotone_le c₀.measurable c₁.measurable.neg hfm
      (fun x y h ↦ neg_le_neg (hga h)) hfmap hneg
    have hc' : ∫⁻ y, ENNReal.ofReal |L₀ y - L₁ y| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        ∫⁻ z, ENNReal.ofReal |f z - g z| ∂gaussianReal 0 1 := by
      simpa only [sub_eq_add_neg, Pi.neg_apply] using hc
    have := integral_abs_le_of_lintegral_le (u := fun y ↦ L₀ y - L₁ y) (w := fun z ↦ f z - g z)
      (i₀.sub i₁) (hfi.sub hgi) hc'
    linarith
  · have hY : totalVariation (P.map (X + G)) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
        (∫ y, |(L₀ y + L₁ y) / 2 - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / 2 := by
      rw [map_add_eq_half hB hX hG hGlaw hind h0]
      exact totalVariation_withDensity_eq ((c₀.add c₁).measurable.div_const 2)
        (fun y ↦ div_nonneg (add_pos (p₀ y) (p₁ y)).le two_pos.le) ((i₀.add i₁).div_const 2)
    rw [hY]
    have hc := lintegral_abs_countermonotone_le (c₀.measurable.div_const 2)
      (c₁.measurable.div_const 2) (fun x y h ↦ div_le_div_of_nonneg_right (hfm h) two_pos.le)
      (fun x y h ↦ div_le_div_of_nonneg_right (hga h) two_pos.le)
      (map_div_two_eq c₀.measurable hfm.measurable hfmap)
      (map_div_two_eq c₁.measurable hga.measurable hgmap) 1
    have hw : Integrable (fun z ↦ f z / 2 + g z / 2 - 1) (gaussianReal 0 1) :=
      ((hfi.div_const 2).add (hgi.div_const 2)).sub (integrable_const 1)
    have hu : Integrable (fun y ↦ L₀ y / 2 + L₁ y / 2 - 1)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ((i₀.div_const 2).add (i₁.div_const 2)).sub (integrable_const 1)
    have := integral_abs_le_of_lintegral_le (u := fun z ↦ f z / 2 + g z / 2 - 1)
      (w := fun y ↦ L₀ y / 2 + L₁ y / 2 - 1) hw hu hc
    have ef : ∀ z, f z / 2 + g z / 2 - 1 = (f z + g z) / 2 - 1 := fun z ↦ by ring
    have eL : ∀ y, L₀ y / 2 + L₁ y / 2 - 1 = (L₀ y + L₁ y) / 2 - 1 := fun y ↦ by ring
    simp only [ef, eL] at this
    linarith

end B0142
