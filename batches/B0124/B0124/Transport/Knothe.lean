module

public import B0124.Transport.TalagrandReal
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

def IsBoundedProbabilityDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z) ∧ (∃ C, ∀ z, f z ≤ C) ∧ ∫ z, f z ∂μ = 1

def TransportEntropyInequality {X : Type} [MeasurableSpace X] (μ : Measure X)
    (c : X → X → ℝ) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (f : Y → X → ℝ), Measurable (Function.uncurry f) →
    (∀ y, IsBoundedProbabilityDensity μ (f y)) →
    ∃ R : Y → X → X, Measurable (Function.uncurry R) ∧ ∀ y,
      μ.map (R y) = μ.withDensity (fun z ↦ ENNReal.ofReal (f y z)) ∧
      ∫⁻ z, ENNReal.ofReal (c (R y z) z) ∂μ ≤ ENNReal.ofReal (2 * ∫ z, f y z * log (f y z) ∂μ)

theorem sub_one_le_mul_log {a : ℝ} (ha : 0 ≤ a) : a - 1 ≤ a * log a := by
  rcases ha.lt_or_eq with ha | rfl
  · have h := log_le_sub_one_of_pos (inv_pos.2 ha)
    rw [log_inv] at h
    have e : a * (a⁻¹ - 1) = 1 - a := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  · simp

section Density

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem IsBoundedProbabilityDensity.integrable [IsFiniteMeasure μ]
    (hf : IsBoundedProbabilityDensity μ f) : Integrable f μ := by
  obtain ⟨hm, h0, ⟨C, hC⟩, -⟩ := hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact hC z)

theorem IsBoundedProbabilityDensity.integrable_mul_log [IsFiniteMeasure μ]
    (hf : IsBoundedProbabilityDensity μ f) : Integrable (fun z ↦ f z * log (f z)) μ := by
  obtain ⟨hm, h0, ⟨C, hC⟩, -⟩ := hf
  exact (integrable_const (1 + C ^ 2)).mono' (hm.mul (measurable_log.comp hm)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_mul_log_le (h0 z) (hC z))

theorem IsBoundedProbabilityDensity.integral_mul_log_nonneg [IsProbabilityMeasure μ]
    (hf : IsBoundedProbabilityDensity μ f) : 0 ≤ ∫ z, f z * log (f z) ∂μ := by
  have h1 : ∫ z, (f z - 1) ∂μ = 0 := by
    rw [integral_sub hf.integrable (integrable_const 1), hf.2.2.2, integral_const]
    simp
  rw [← h1]
  exact integral_mono (hf.integrable.sub (integrable_const 1)) hf.integrable_mul_log
    fun z ↦ sub_one_le_mul_log (hf.2.1 z)

theorem IsBoundedProbabilityDensity.isProbabilityMeasure_withDensity [IsFiniteMeasure μ]
    (hf : IsBoundedProbabilityDensity μ f) :
    IsProbabilityMeasure (μ.withDensity fun z ↦ ENNReal.ofReal (f z)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.2.1), hf.2.2.2,
      ENNReal.ofReal_one]⟩

end Density

theorem integrable_of_le_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z) {C : ℝ}
    (hC : ∀ z, f z ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact hC z)

theorem integrable_mul_log_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z) {C : ℝ}
    (hC : ∀ z, f z ≤ C) : Integrable (fun z ↦ f z * log (f z)) μ :=
  (integrable_const (1 + C ^ 2)).mono' (hm.mul (measurable_log.comp hm)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_mul_log_le (h0 z) (hC z))

theorem map_withDensity_comp {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (μ : Measure X) (e : X ≃ᵐ X') {f : X' → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun a ↦ f (e a))).map e = (μ.map e).withDensity f := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, setLIntegral_map hS hf e.measurable]

theorem TransportEntropyInequality.map {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    {μ : Measure X} {ν : Measure X'} {c : X → X → ℝ} (h : TransportEntropyInequality μ c)
    (e : X ≃ᵐ X') (he : MeasurePreserving e μ ν) (c' : X' → X' → ℝ)
    (hc : ∀ a b, c' (e a) (e b) = c a b) : TransportEntropyInequality ν c' := by
  intro Y _ f hf hd
  set f' : Y → X → ℝ := fun y a ↦ f y (e a)
  have hf' : Measurable (Function.uncurry f') :=
    hf.comp (measurable_fst.prodMk (e.measurable.comp measurable_snd))
  have hd' : ∀ y, IsBoundedProbabilityDensity μ (f' y) := by
    intro y
    obtain ⟨hm, h0, ⟨C, hC⟩, h1⟩ := hd y
    refine ⟨hm.comp e.measurable, fun a ↦ h0 _, ⟨C, fun a ↦ hC _⟩, ?_⟩
    rw [← h1, ← he.map_eq, integral_map_equiv]
  obtain ⟨R, hRm, hR⟩ := h Y f' hf' hd'
  have hRy : ∀ y, Measurable (R y) := fun y ↦ hRm.comp measurable_prodMk_left
  refine ⟨fun y b ↦ e (R y (e.symm b)), ?_, fun y ↦ ⟨?_, ?_⟩⟩
  · exact e.measurable.comp
      (hRm.comp (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)))
  · have e1 : (fun b ↦ e (R y (e.symm b))) ∘ e = e ∘ R y := by
      ext a
      simp
    have hg : Measurable fun b ↦ e (R y (e.symm b)) :=
      e.measurable.comp ((hRy y).comp e.symm.measurable)
    show Measure.map (fun b ↦ e (R y (e.symm b))) ν = _
    rw [← he.map_eq, Measure.map_map hg e.measurable, e1,
      ← Measure.map_map e.measurable (hRy y), (hR y).1]
    exact map_withDensity_comp μ e (hd y).1.ennreal_ofReal
  · rw [← he.map_eq, lintegral_map_equiv, integral_map_equiv]
    simp only [MeasurableEquiv.symm_apply_apply, hc]
    exact (hR y).2

theorem transportEntropyInequality_pi_zero :
    TransportEntropyInequality (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1)
      (fun a b ↦ ∑ i, (a i - b i) ^ 2) := by
  intro Y _ f hf hd
  refine ⟨fun _ z ↦ z, measurable_snd, fun y ↦ ⟨?_, ?_⟩⟩
  · have h1 : ∀ z, f y z = 1 := by
      intro z
      have h := (hd y).2.2.2
      rw [integral_unique, probReal_univ, one_smul] at h
      convert h using 2
    simp only [h1, ENNReal.ofReal_one]
    rw [Measure.map_id', show (fun _ : Fin 0 → ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  · simp

theorem transportEntropyInequality_prod {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {c : X → X → ℝ} (hc : ∀ a b, 0 ≤ c a b)
    (hcm : Measurable (Function.uncurry c)) (h : TransportEntropyInequality ν c) :
    TransportEntropyInequality ((gaussianReal 0 1).prod ν)
      (fun a b ↦ (a.1 - b.1) ^ 2 + c a.2 b.2) := by
  intro Y _ f hf hd
  have hF : Measurable (fun p : (Y × ℝ) × X ↦ f p.1.1 (p.1.2, p.2)) :=
    hf.comp (f := fun p : (Y × ℝ) × X ↦ (p.1.1, (p.1.2, p.2))) (by fun_prop)
  have hsec : ∀ y t, Measurable fun z ↦ f y (t, z) := fun y t ↦
    (hd y).1.comp measurable_prodMk_left
  have hbd : ∀ y, ∃ C, ∀ p, f y p ≤ C := fun y ↦ (hd y).2.2.1
  have hsecint : ∀ y t, Integrable (fun z ↦ f y (t, z)) ν := fun y t ↦ by
    obtain ⟨C, hC⟩ := hbd y
    exact integrable_of_le_of_nonneg (hsec y t) (fun z ↦ (hd y).2.1 _) (fun z ↦ hC _)
  obtain ⟨f1, hf1def⟩ : ∃ f1 : Y → ℝ → ℝ, ∀ y t, f1 y t = ∫ z, f y (t, z) ∂ν :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hf1 : Measurable (Function.uncurry f1) := by
    have e : Function.uncurry f1 = fun q : Y × ℝ ↦ ∫ z, f q.1 (q.2, z) ∂ν := by
      funext q
      exact hf1def q.1 q.2
    rw [e]
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hf1d : ∀ y, IsBoundedProbabilityDensity (gaussianReal 0 1) (f1 y) := by
    intro y
    obtain ⟨C, hC⟩ := hbd y
    refine ⟨hf1.comp measurable_prodMk_left, fun t ↦ by
      rw [hf1def]; exact integral_nonneg fun z ↦ (hd y).2.1 _, ⟨C, fun t ↦ ?_⟩, ?_⟩
    · rw [hf1def]
      calc ∫ z, f y (t, z) ∂ν ≤ ∫ _z, C ∂ν :=
            integral_mono (hsecint y t) (integrable_const C) fun z ↦ hC _
        _ = C := by simp
    · simp_rw [hf1def]
      rw [← (hd y).2.2.2, integral_prod _ (hd y).integrable]
  obtain ⟨κ, hκdef⟩ : ∃ κ : Kernel Y ℝ, κ = Kernel.withDensity
      (Kernel.const Y (gaussianReal 0 1)) (fun y t ↦ ENNReal.ofReal (f1 y t)) := ⟨_, rfl⟩
  have hκ : ∀ y, κ y = (gaussianReal 0 1).withDensity fun t ↦ ENNReal.ofReal (f1 y t) := by
    intro y
    rw [hκdef, Kernel.withDensity_apply _ hf1.ennreal_ofReal, Kernel.const_apply]
  have : IsMarkovKernel κ :=
    ⟨fun y ↦ by rw [hκ]; exact (hf1d y).isProbabilityMeasure_withDensity⟩
  obtain ⟨R1, hR1def⟩ : ∃ R1 : Y → ℝ → ℝ, ∀ y g, R1 y g = quantile (κ y) (B0070.normalCdf g) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hR1 : Measurable (Function.uncurry R1) := by
    have e : Function.uncurry R1 = fun p : Y × ℝ ↦ quantile (κ p.1) (B0070.normalCdf p.2) := by
      funext p
      exact hR1def p.1 p.2
    rw [e]
    exact measurable_quantile_normalCdf_kernel κ
  have hR1y : ∀ y, Measurable (R1 y) := fun y ↦ hR1.comp measurable_prodMk_left
  have hR1e : ∀ y, R1 y = fun g ↦ quantile ((gaussianReal 0 1).withDensity
      fun t ↦ ENNReal.ofReal (f1 y t)) (B0070.normalCdf g) := fun y ↦ by
    funext g
    rw [hR1def, hκ]
  have hR1map : ∀ y, (gaussianReal 0 1).map (R1 y) =
      (gaussianReal 0 1).withDensity fun t ↦ ENNReal.ofReal (f1 y t) := by
    intro y
    have := (hf1d y).isProbabilityMeasure_withDensity
    rw [hR1e]
    exact map_quantile_normalCdf _
  have hR1cost : ∀ y, Integrable (fun g ↦ (R1 y g - g) ^ 2) (gaussianReal 0 1) ∧
      ∫ g, (R1 y g - g) ^ 2 ∂gaussianReal 0 1 ≤
        2 * ∫ t, f1 y t * log (f1 y t) ∂gaussianReal 0 1 := by
    intro y
    obtain ⟨hm, h0, ⟨C, hC⟩, h1⟩ := hf1d y
    rw [hR1e]
    exact integral_quantile_normalCdf_sub_sq_le hm h0 hC h1
  obtain ⟨f', hf'def⟩ : ∃ f' : Y × ℝ → X → ℝ, ∀ q z,
      f' q z = if f1 q.1 q.2 = 0 then 1 else f q.1 (q.2, z) / f1 q.1 q.2 := ⟨_, fun _ _ ↦ rfl⟩
  have hf' : Measurable (Function.uncurry f') := by
    have e : Function.uncurry f' = fun p : (Y × ℝ) × X ↦
        if f1 p.1.1 p.1.2 = 0 then (1 : ℝ) else f p.1.1 (p.1.2, p.2) / f1 p.1.1 p.1.2 := by
      funext p
      exact hf'def p.1 p.2
    rw [e]
    exact Measurable.ite (measurableSet_eq_fun (hf1.comp measurable_fst) measurable_const)
      measurable_const (hF.div (hf1.comp measurable_fst))
  have hf'd : ∀ q, IsBoundedProbabilityDensity ν (f' q) := by
    intro q
    obtain ⟨C, hC⟩ := hbd q.1
    by_cases hq : f1 q.1 q.2 = 0
    · have e : f' q = fun _ ↦ 1 := by
        funext z
        simp only [hf'def, hq, ite_true]
      rw [e]
      exact ⟨measurable_const, fun _ ↦ zero_le_one, ⟨1, fun _ ↦ le_rfl⟩, by simp⟩
    · have hpos : 0 < f1 q.1 q.2 := lt_of_le_of_ne ((hf1d q.1).2.1 q.2) (Ne.symm hq)
      have e : f' q = fun z ↦ f q.1 (q.2, z) / f1 q.1 q.2 := by
        funext z
        simp only [hf'def, hq, ite_false]
      rw [e]
      refine ⟨(hsec q.1 q.2).div_const _, fun z ↦ div_nonneg ((hd q.1).2.1 _) hpos.le,
        ⟨C / f1 q.1 q.2, fun z ↦ div_le_div_of_nonneg_right (hC _) hpos.le⟩, ?_⟩
      rw [integral_div, ← hf1def]
      exact div_self hq
  obtain ⟨R', hR'm, hR'⟩ := h (Y × ℝ) f' hf' hf'd
  have hR'q : ∀ q, Measurable (R' q) := fun q ↦ hR'm.comp measurable_prodMk_left
  refine ⟨fun y p ↦ (R1 y p.1, R' (y, R1 y p.1) p.2), ?_, fun y ↦ ⟨?_, ?_⟩⟩
  · have h1 : Measurable fun q : Y × (ℝ × X) ↦ R1 q.1 q.2.1 :=
      hR1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact h1.prodMk (hR'm.comp ((measurable_fst.prodMk h1).prodMk
      (measurable_snd.comp measurable_snd)))
  · have hRy : Measurable fun p : ℝ × X ↦ (R1 y p.1, R' (y, R1 y p.1) p.2) :=
      ((hR1y y).comp measurable_fst).prodMk (hR'm.comp ((measurable_const.prodMk
        ((hR1y y).comp measurable_fst)).prodMk measurable_snd))
    ext S hS
    rw [Measure.map_apply hRy hS, withDensity_apply _ hS, Measure.prod_apply (hRy hS)]
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → ℝ≥0∞, ∀ t,
        Φ t = ∫⁻ z, S.indicator (fun p ↦ ENNReal.ofReal (f' (y, p.1) p.2)) (t, z) ∂ν :=
      ⟨_, fun _ ↦ rfl⟩
    have hΦm : Measurable Φ := by
      have e : Φ = fun t ↦ ∫⁻ z, S.indicator (fun p ↦ ENNReal.ofReal (f' (y, p.1) p.2))
          (t, z) ∂ν := funext hΦdef
      rw [e]
      exact Measurable.lintegral_prod_right' ((hf'.comp ((measurable_const.prodMk
        measurable_fst).prodMk measurable_snd)).ennreal_ofReal.indicator hS)
    have hfib : ∀ g1, ν (Prod.mk g1 ⁻¹' ((fun p : ℝ × X ↦ (R1 y p.1, R' (y, R1 y p.1) p.2)) ⁻¹'
        S)) = Φ (R1 y g1) := by
      intro g1
      have e : Prod.mk g1 ⁻¹' ((fun p : ℝ × X ↦ (R1 y p.1, R' (y, R1 y p.1) p.2)) ⁻¹' S) =
          R' (y, R1 y g1) ⁻¹' (Prod.mk (R1 y g1) ⁻¹' S) := by
        ext z
        simp only [mem_preimage]
      rw [e, ← Measure.map_apply (hR'q _) (measurable_prodMk_left hS), (hR' (y, R1 y g1)).1,
        withDensity_apply _ (measurable_prodMk_left hS),
        ← lintegral_indicator (measurable_prodMk_left hS), hΦdef]
      congr 1
    simp_rw [hfib]
    rw [← lintegral_map hΦm (hR1y y), hR1map y,
      lintegral_withDensity_eq_lintegral_mul _ (hf1d y).1.ennreal_ofReal hΦm,
      ← lintegral_indicator hS,
      lintegral_prod _ ((hd y).1.ennreal_ofReal.indicator hS).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [Pi.mul_apply, hΦdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases ht : f1 y t = 0
    · rw [ht, ENNReal.ofReal_zero]
      simp only [zero_mul, lintegral_zero]
      symm
      refine le_antisymm ?_ zero_le
      calc ∫⁻ z, S.indicator (fun a ↦ ENNReal.ofReal (f y a)) (t, z) ∂ν ≤
            ∫⁻ z, ENNReal.ofReal (f y (t, z)) ∂ν :=
            lintegral_mono fun z ↦ indicator_le_self _ _ (t, z)
        _ = ENNReal.ofReal (∫ z, f y (t, z) ∂ν) :=
            (ofReal_integral_eq_lintegral_ofReal (hsecint y t)
              (ae_of_all _ fun z ↦ (hd y).2.1 _)).symm
        _ = 0 := by rw [← hf1def, ht, ENNReal.ofReal_zero]
    · have hpos : 0 < f1 y t := lt_of_le_of_ne ((hf1d y).2.1 t) (Ne.symm ht)
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : (t, z) ∈ S
      · simp only [indicator_of_mem hz, hf'def, ht, ite_false]
        rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ ht]
      · simp only [indicator_of_notMem hz, mul_zero]
  · obtain ⟨D', hD'def⟩ : ∃ D' : Y × ℝ → ℝ, ∀ q, D' q = ∫ z, f' q z * log (f' q z) ∂ν :=
      ⟨_, fun _ ↦ rfl⟩
    have hD'0 : ∀ q, 0 ≤ D' q := fun q ↦ by
      rw [hD'def]
      exact (hf'd q).integral_mul_log_nonneg
    have hD'm : Measurable fun t ↦ D' (y, t) := by
      have e : (fun t ↦ D' (y, t)) = fun t ↦ ∫ z, f' (y, t) z * log (f' (y, t) z) ∂ν :=
        funext fun t ↦ hD'def _
      rw [e]
      exact ((hf'.mul (measurable_log.comp hf')).comp ((measurable_const.prodMk
        measurable_fst).prodMk measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
    obtain ⟨C, hC⟩ := hbd y
    have hchain : ∀ t, f1 y t * D' (y, t) =
        ∫ z, f y (t, z) * log (f y (t, z)) ∂ν - f1 y t * log (f1 y t) := by
      intro t
      have hsl : Integrable (fun z ↦ f y (t, z) * log (f y (t, z))) ν :=
        integrable_mul_log_of_le (hsec y t) (fun z ↦ (hd y).2.1 _) (fun z ↦ hC _)
      by_cases ht : f1 y t = 0
      · have hz : (fun z ↦ f y (t, z)) =ᵐ[ν] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun z ↦ (hd y).2.1 _) (hsecint y t)).1
            (by rw [← hf1def]; exact ht)
        have h2 : ∫ z, f y (t, z) * log (f y (t, z)) ∂ν = 0 := by
          rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
            filter_upwards [hz] with z hz
            simp only [Pi.zero_apply] at hz
            simp [hz])]
          simp
        rw [ht, h2]
        ring
      · rw [hD'def, ← integral_const_mul]
        have hpt : ∀ z, f1 y t * (f' (y, t) z * log (f' (y, t) z)) =
            f y (t, z) * log (f y (t, z)) - log (f1 y t) * f y (t, z) := by
          intro z
          rw [hf'def]
          simp only [ht, ite_false]
          rcases ((hd y).2.1 (t, z)).lt_or_eq with hz | hz
          · rw [log_div hz.ne' ht]
            field_simp
          · rw [← hz]
            simp
        simp_rw [hpt]
        rw [integral_sub hsl ((hsecint y t).const_mul _), integral_const_mul, ← hf1def]
        ring
    have hH : Integrable (fun t ↦ ∫ z, f y (t, z) * log (f y (t, z)) ∂ν) (gaussianReal 0 1) :=
      (hd y).integrable_mul_log.integral_prod_left
    have hf1log := (hf1d y).integrable_mul_log
    have hint2 : Integrable (fun t ↦ 2 * (f1 y t * D' (y, t))) (gaussianReal 0 1) := by
      simp_rw [hchain]
      exact (hH.sub hf1log).const_mul 2
    have hcm' : Measurable fun p : ℝ × X ↦ c (R' (y, R1 y p.1) p.2) p.2 :=
      hcm.comp ((hR'm.comp ((measurable_const.prodMk ((hR1y y).comp measurable_fst)).prodMk
        measurable_snd)).prodMk measurable_snd)
    have ha : Measurable fun g : ℝ ↦ (R1 y g - g) ^ 2 := ((hR1y y).sub measurable_id).pow_const 2
    have step1 : ∀ g1, ∫⁻ g', ENNReal.ofReal ((R1 y g1 - g1) ^ 2 + c (R' (y, R1 y g1) g') g') ∂ν ≤
        ENNReal.ofReal ((R1 y g1 - g1) ^ 2) + ENNReal.ofReal (2 * D' (y, R1 y g1)) := by
      intro g1
      simp_rw [ENNReal.ofReal_add (sq_nonneg _) (hc _ _)]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hD'def]
      exact add_le_add le_rfl (hR' (y, R1 y g1)).2
    show ∫⁻ p, ENNReal.ofReal ((R1 y p.1 - p.1) ^ 2 + c (R' (y, R1 y p.1) p.2) p.2)
      ∂((gaussianReal 0 1).prod ν) ≤ _
    rw [lintegral_prod (fun p : ℝ × X ↦ ENNReal.ofReal ((R1 y p.1 - p.1) ^ 2 +
      c (R' (y, R1 y p.1) p.2) p.2))
      ((ha.comp measurable_fst).add hcm').ennreal_ofReal.aemeasurable]
    dsimp only
    calc ∫⁻ g1, ∫⁻ g', ENNReal.ofReal ((R1 y g1 - g1) ^ 2 + c (R' (y, R1 y g1) g') g') ∂ν
          ∂gaussianReal 0 1
        ≤ ∫⁻ g1, (ENNReal.ofReal ((R1 y g1 - g1) ^ 2) + ENNReal.ofReal (2 * D' (y, R1 y g1)))
          ∂gaussianReal 0 1 := lintegral_mono step1
      _ = ∫⁻ g1, ENNReal.ofReal ((R1 y g1 - g1) ^ 2) ∂gaussianReal 0 1 +
          ∫⁻ t, ENNReal.ofReal (f1 y t) * ENNReal.ofReal (2 * D' (y, t)) ∂gaussianReal 0 1 := by
          rw [lintegral_add_left ha.ennreal_ofReal]
          congr 1
          rw [← lintegral_map (f := fun t ↦ ENNReal.ofReal (2 * D' (y, t)))
            (hD'm.const_mul 2).ennreal_ofReal (hR1y y), hR1map y,
            lintegral_withDensity_eq_lintegral_mul _ (hf1d y).1.ennreal_ofReal
              (hD'm.const_mul 2).ennreal_ofReal]
          rfl
      _ = ENNReal.ofReal (∫ g, (R1 y g - g) ^ 2 ∂gaussianReal 0 1) +
          ENNReal.ofReal (∫ t, 2 * (f1 y t * D' (y, t)) ∂gaussianReal 0 1) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hR1cost y).1 (ae_of_all _ fun _ ↦ sq_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun t ↦
              mul_nonneg zero_le_two (mul_nonneg ((hf1d y).2.1 t) (hD'0 _)))]
          congr 1
          refine lintegral_congr fun t ↦ ?_
          rw [← ENNReal.ofReal_mul ((hf1d y).2.1 t)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (2 * ∫ t, f1 y t * log (f1 y t) ∂gaussianReal 0 1) +
          ENNReal.ofReal (∫ t, 2 * (f1 y t * D' (y, t)) ∂gaussianReal 0 1) :=
          add_le_add (ENNReal.ofReal_le_ofReal (hR1cost y).2) le_rfl
      _ = ENNReal.ofReal (2 * ∫ p, f y p * log (f y p) ∂((gaussianReal 0 1).prod ν)) := by
          rw [← ENNReal.ofReal_add (by linarith [(hf1d y).integral_mul_log_nonneg])
            (integral_nonneg fun t ↦
              mul_nonneg zero_le_two (mul_nonneg ((hf1d y).2.1 t) (hD'0 _)))]
          congr 1
          simp_rw [hchain]
          rw [integral_prod _ (hd y).integrable_mul_log, integral_const_mul,
            integral_sub hH hf1log]
          ring

theorem transportEntropyInequality_pi (n : ℕ) :
    TransportEntropyInequality (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun a b ↦ ∑ i, (a i - b i) ^ 2) := by
  induction n with
  | zero => exact transportEntropyInequality_pi_zero
  | succ n ih =>
    have hprod := transportEntropyInequality_prod
      (fun a b ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i - b i)) (by fun_prop) ih
    have hmp := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0)
    refine hprod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm hmp _ ?_
    intro a b
    rw [Fin.sum_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem exists_map_sq_le_two_mul_entropy {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : IsBoundedProbabilityDensity (stdGaussian E) f) :
    ∃ R : E → E, Measurable R ∧
      (stdGaussian E).map R = (stdGaussian E).withDensity (fun z ↦ ENNReal.ofReal (f z)) ∧
      Integrable (fun z ↦ ‖R z - z‖ ^ 2) (stdGaussian E) ∧
      ∫ z, ‖R z - z‖ ^ 2 ∂stdGaussian E ≤ 2 * ∫ z, f z * log (f z) ∂stdGaussian E := by
  set b := stdOrthonormalBasis ℝ E
  let L : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).trans b.repr.symm.toMeasurableEquiv
  have hL : ∀ w, L w = ∑ i, w i • b i := fun w ↦ by
    rw [show L w = b.repr.symm (WithLp.toLp 2 w) from rfl, ← b.sum_repr_symm]
  have hLmp : MeasurePreserving L (Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦
      gaussianReal 0 1) (stdGaussian E) := by
    refine ⟨L.measurable, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    congr 1
    funext w
    exact hL w
  have hcost : ∀ w w' : Fin (Module.finrank ℝ E) → ℝ,
      ‖L w - L w'‖ ^ 2 = ∑ i, (w i - w' i) ^ 2 := by
    intro w w'
    change ‖b.repr.symm (WithLp.toLp 2 w) - b.repr.symm (WithLp.toLp 2 w')‖ ^ 2 = _
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← WithLp.toLp_sub, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hT := (transportEntropyInequality_pi (Module.finrank ℝ E)).map L hLmp
    (fun a b ↦ ‖a - b‖ ^ 2) hcost
  obtain ⟨R, hRm, hR⟩ := hT Unit (fun _ ↦ f) (hf.1.comp measurable_snd) (fun _ ↦ hf)
  have hRm' : Measurable (R ()) := hRm.comp measurable_prodMk_left
  have hnn : 0 ≤ᵐ[stdGaussian E] fun z ↦ ‖R () z - z‖ ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hmeas : Measurable fun z ↦ ‖R () z - z‖ ^ 2 := (hRm'.sub measurable_id).norm.pow_const 2
  have hfin := (hR ()).2
  refine ⟨R (), hRm', (hR ()).1, ⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two hf.integral_mul_log_nonneg) hfin

end B0124
