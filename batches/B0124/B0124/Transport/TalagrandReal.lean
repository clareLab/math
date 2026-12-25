module

public import B0124.Transport.Quantile
public import B0124.Gaussian.Threshold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

theorem phi_eq_integral_Ioi_abs (x : ℝ) : phi x = ∫ r in Ioi |x|, r * phi r := by
  rcases abs_choice x with h | h
  · rw [h, integral_Ioi_mul_phi]
  · rw [h, integral_Ioi_mul_phi, phi_neg]

theorem integrable_mul_phi : Integrable (fun x : ℝ ↦ x * phi x) := by
  simpa using integrable_pow_mul_phi 1

theorem lintegral_deriv_mul_phi_le {τ : ℝ → ℝ} (hτ : Monotone τ) :
    ∫⁻ x, ENNReal.ofReal (deriv τ x * phi x) ≤
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r * phi r * (τ r - τ (-r))) := by
  have hd : Measurable (deriv τ) := measurable_deriv τ
  have hnn : ∀ x, 0 ≤ deriv τ x := fun x ↦ hτ.deriv_nonneg
  have hm : Measurable fun r : ℝ ↦ ENNReal.ofReal (r * phi r) :=
    (measurable_id.mul measurable_phi).ennreal_ofReal
  set G : ℝ → ℝ → ℝ≥0∞ := fun x r ↦ ENNReal.ofReal (deriv τ x) * ENNReal.ofReal (r * phi r)
  have step1 : ∀ x, ENNReal.ofReal (deriv τ x * phi x) = ∫⁻ r, (Ioi |x|).indicator (G x) r := by
    intro x
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hm,
      ENNReal.ofReal_mul (hnn x), phi_eq_integral_Ioi_abs x,
      ofReal_integral_eq_lintegral_ofReal integrable_mul_phi.integrableOn]
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr ↦
      mul_nonneg ((abs_nonneg x).trans (le_of_lt hr)) (phi_nonneg r))
  have hmeas : AEMeasurable (Function.uncurry fun x r ↦ (Ioi |x|).indicator (G x) r)
      (volume.prod volume) := by
    have e : (Function.uncurry fun x r ↦ (Ioi |x|).indicator (G x) r) =
        {p : ℝ × ℝ | |p.1| < p.2}.indicator (fun p ↦ G p.1 p.2) := by
      ext ⟨x, r⟩
      simp only [Function.uncurry_apply_pair, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [e]
    refine (Measurable.indicator ?_ (measurableSet_lt (by fun_prop) measurable_snd)).aemeasurable
    exact (hd.comp measurable_fst).ennreal_ofReal.mul (hm.comp measurable_snd)
  have step2 : ∀ r, ∫⁻ x, (Ioi |x|).indicator (G x) r ≤
      (Ioi 0).indicator (fun r ↦ ENNReal.ofReal (r * phi r * (τ r - τ (-r)))) r := by
    intro r
    have e : ∀ x, (Ioi |x|).indicator (G x) r =
        (Ioo (-r) r).indicator (fun x ↦ G x r) x := by
      intro x
      simp only [indicator_apply, mem_Ioi, mem_Ioo]
      congr 1
      exact propext abs_lt
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioo]
    rcases le_or_gt r 0 with hr | hr
    · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    rw [indicator_of_mem (mem_Ioi.2 hr)]
    simp only [G]
    rw [lintegral_mul_const _ hd.ennreal_ofReal]
    have hmono : MonotoneOn τ (uIcc (-r) r) := hτ.monotoneOn _
    have hii := hmono.intervalIntegrable_deriv
    have hle := hmono.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (hτ (by linarith : -r ≤ r)))] at hle
    have hI : ∫⁻ x in Ioo (-r) r, ENNReal.ofReal (deriv τ x) =
        ENNReal.ofReal (∫ x in (-r)..r, deriv τ x) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal]
      · exact (hii.1).mono_set Ioo_subset_Ioc_self
      · exact ae_of_all _ fun x ↦ hnn x
    rw [hI, ← ENNReal.ofReal_mul' (mul_nonneg hr.le (phi_nonneg r))]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hle.2
      (mul_nonneg hr.le (phi_nonneg r))).trans_eq (by ring))
  calc ∫⁻ x, ENNReal.ofReal (deriv τ x * phi x) = ∫⁻ x, ∫⁻ r, (Ioi |x|).indicator (G x) r :=
        lintegral_congr step1
    _ = ∫⁻ r, ∫⁻ x, (Ioi |x|).indicator (G x) r := lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ r, (Ioi 0).indicator (fun r ↦ ENNReal.ofReal (r * phi r * (τ r - τ (-r)))) r :=
        lintegral_mono step2
    _ = _ := lintegral_indicator measurableSet_Ioi _

theorem lintegral_deriv_mul_phi_le_ofReal {τ : ℝ → ℝ} (hτ : Monotone τ)
    (hk : Integrable fun s ↦ s * τ s * phi s) :
    0 ≤ ∫ s, s * τ s * phi s ∧
      ∫⁻ x, ENNReal.ofReal (deriv τ x * phi x) ≤ ENNReal.ofReal (∫ s, s * τ s * phi s) := by
  set k : ℝ → ℝ := fun s ↦ s * τ s * phi s
  have hkn : Integrable fun r ↦ k (-r) := hk.comp_neg
  have e1 : ∀ r, r * phi r * (τ r - τ (-r)) = k r + k (-r) := by
    intro r
    simp only [k, phi_neg]
    ring
  have hint : IntegrableOn (fun r ↦ r * phi r * (τ r - τ (-r))) (Ioi 0) := by
    simp_rw [e1]
    exact (hk.add hkn).integrableOn
  have hnn0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * phi r * (τ r - τ (-r)) := fun r hr ↦
    mul_nonneg (mul_nonneg (le_of_lt hr) (phi_nonneg r))
      (sub_nonneg.2 (hτ (by linarith [mem_Ioi.1 hr])))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r ↦ r * phi r * (τ r - τ (-r)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn0)
  have e2 : ∫ r in Ioi 0, r * phi r * (τ r - τ (-r)) = ∫ s, k s := by
    simp_rw [e1]
    rw [integral_add hk.integrableOn hkn.integrableOn, integral_comp_neg_Ioi 0 k, neg_zero,
      add_comm]
    exact intervalIntegral.integral_Iic_add_Ioi hk.integrableOn hk.integrableOn
  refine ⟨?_, ?_⟩
  · change 0 ≤ ∫ s, k s
    rw [← e2]
    exact setIntegral_nonneg measurableSet_Ioi hnn0
  · refine (lintegral_deriv_mul_phi_le hτ).trans (le_of_eq ?_)
    change _ = ENNReal.ofReal (∫ s, k s)
    rw [← e2, ofReal_integral_eq_lintegral_ofReal hint hnn]

theorem integrable_gaussianReal_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔ Integrable fun x ↦ phi x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have e : (fun x ↦ (gaussianPDF 0 1 x).toReal • f x) = fun x ↦ phi x * f x := by
    ext x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_zero_one, smul_eq_mul]
  rw [e]

theorem integral_deriv_le_integral_mul {τ : ℝ → ℝ} (hτ : Monotone τ)
    (hint : Integrable (fun g ↦ g * τ g) (gaussianReal 0 1)) :
    Integrable (deriv τ) (gaussianReal 0 1) ∧
      ∫ g, deriv τ g ∂gaussianReal 0 1 ≤ ∫ g, g * τ g ∂gaussianReal 0 1 := by
  have hk : Integrable fun s ↦ s * τ s * phi s := by
    have h := integrable_gaussianReal_iff.1 hint
    refine h.congr (ae_of_all _ fun s ↦ ?_)
    show phi s * (s * τ s) = s * τ s * phi s
    ring
  obtain ⟨hk0, hB⟩ := lintegral_deriv_mul_phi_le_ofReal hτ hk
  have hnn : ∀ x, 0 ≤ phi x * deriv τ x := fun x ↦ mul_nonneg (phi_nonneg x) hτ.deriv_nonneg
  have hmeas : Measurable fun x ↦ phi x * deriv τ x := measurable_phi.mul (measurable_deriv τ)
  have hlin : ∫⁻ x, ENNReal.ofReal (phi x * deriv τ x) ≤ ENNReal.ofReal (∫ s, s * τ s * phi s) :=
    (le_of_eq (lintegral_congr fun x ↦ by rw [mul_comm])).trans hB
  have hI : Integrable fun x ↦ phi x * deriv τ x := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨integrable_gaussianReal_iff.2 hI, ?_⟩
  rw [integral_gaussianReal_eq, integral_gaussianReal_eq]
  simp only [smul_eq_mul]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable]
  have e : ∫ s, s * τ s * phi s = ∫ x, phi x * (x * τ x) := by
    congr 1
    ext x
    ring
  rw [← e]
  exact ENNReal.toReal_le_of_le_ofReal hk0 hlin

theorem abs_mul_log_le {x C : ℝ} (hx : 0 ≤ x) (hC : x ≤ C) : |x * log x| ≤ 1 + C ^ 2 := by
  rcases hx.lt_or_eq with hx | rfl
  · rcases le_or_gt x 1 with h1 | h1
    · have := abs_log_mul_self_lt x hx h1
      rw [mul_comm]
      nlinarith [sq_nonneg C]
    · have hl0 : 0 ≤ log x := log_nonneg h1.le
      have hl1 : log x ≤ x - 1 := log_le_sub_one_of_pos hx
      rw [abs_of_nonneg (mul_nonneg hx.le hl0)]
      nlinarith
  · simp only [zero_mul, abs_zero]
    positivity

theorem integral_quantile_normalCdf_sub_sq_le {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ t, 0 ≤ h t) {C : ℝ} (hC : ∀ t, h t ≤ C) (h1 : ∫ t, h t ∂gaussianReal 0 1 = 1) :
    Integrable (fun g ↦ (quantile ((gaussianReal 0 1).withDensity fun t ↦ ENNReal.ofReal (h t))
      (B0070.normalCdf g) - g) ^ 2) (gaussianReal 0 1) ∧
    ∫ g, (quantile ((gaussianReal 0 1).withDensity fun t ↦ ENNReal.ofReal (h t))
      (B0070.normalCdf g) - g) ^ 2 ∂gaussianReal 0 1 ≤
      2 * ∫ t, h t * log (h t) ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1 with hγ
  set ν := γ.withDensity fun t ↦ ENNReal.ofReal (h t) with hν
  have hint : Integrable h γ := (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]; exact hC t)
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0), h1, ENNReal.ofReal_one]⟩
  have hνNN : ν = γ.withDensity fun t ↦ ((h t).toNNReal : ℝ≥0∞) := rfl
  have hνint : ∀ f : ℝ → ℝ, ∫ t, f t ∂ν = ∫ t, h t * f t ∂γ := by
    intro f
    rw [hνNN, integral_withDensity_eq_integral_smul hm.real_toNNReal]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h0 t)]
  have hνintg : ∀ f : ℝ → ℝ, Integrable f ν ↔ Integrable (fun t ↦ h t * f t) γ := by
    intro f
    rw [hνNN, integrable_withDensity_iff_integrable_smul hm.real_toNNReal]
    refine integrable_congr (ae_of_all _ fun t ↦ ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h0 t)]
  set τ : ℝ → ℝ := fun g ↦ quantile ν (B0070.normalCdf g) with hτdef
  show Integrable (fun g ↦ (τ g - g) ^ 2) γ ∧ ∫ g, (τ g - g) ^ 2 ∂γ ≤ _
  have hτm : Measurable τ := measurable_quantile_normalCdf
  have hτmono : Monotone τ := monotone_quantile_normalCdf
  have hmap : γ.map τ = ν := map_quantile_normalCdf ν
  have hsqγ : Integrable (fun t : ℝ ↦ t ^ 2) γ := by
    refine integrable_gaussianReal_iff.2 ((integrable_pow_mul_phi 2).congr
      (ae_of_all _ fun t ↦ ?_))
    show t ^ 2 * phi t = phi t * t ^ 2
    ring
  have hsqν : Integrable (fun t : ℝ ↦ t ^ 2) ν := by
    rw [hνintg]
    refine (hsqγ.const_mul C).mono' (hm.mul (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 t) (sq_nonneg t))]
    exact mul_le_mul_of_nonneg_right (hC t) (sq_nonneg t)
  have hτ2 : Integrable (fun g ↦ τ g ^ 2) γ := by
    have h2 := hsqν
    rw [← hmap, integrable_map_measure (by fun_prop) hτm.aemeasurable] at h2
    exact h2
  have hg2 : ∫ g, g ^ 2 ∂γ = 1 := by
    have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable
      (by simp [integral_id_gaussianReal])] at h2
    simpa using h2
  have hgτ : Integrable (fun g ↦ g * τ g) γ :=
    ((hsqγ.add hτ2).div_const 2).mono' (measurable_id.mul hτm).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_mul]
        nlinarith [sq_nonneg (|g| - |τ g|), sq_abs g, sq_abs (τ g)])
  obtain ⟨hdint, hdle⟩ := integral_deriv_le_integral_mul hτmono hgτ
  have hint2 : Integrable (fun g ↦ (τ g - g) ^ 2) γ :=
    ((hτ2.sub (hgτ.const_mul 2)).add hsqγ).congr (ae_of_all _ fun g ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring)
  refine ⟨hint2, ?_⟩
  set F := cdf ν
  have hφint : Integrable fun s ↦ h s * phi s :=
    (integrable_phi.const_mul C).mono' (hm.mul measurable_phi).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 s) (phi_nonneg s))]
        exact mul_le_mul_of_nonneg_right (hC s) (phi_nonneg s))
  have hF : ∀ t, F t = ∫ s in Iic t, h s * phi s := by
    intro t
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, hνint,
      integral_gaussianReal_eq, ← integral_indicator measurableSet_Iic]
    congr 1
    ext s
    by_cases hs : s ∈ Iic t <;> simp [hs, mul_comm]
  have hF2 : ∀ t, F t = F 0 + ∫ s in (0 : ℝ)..t, h s * phi s := by
    intro t
    have h2 := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := t) hφint.integrableOn
      hφint.integrableOn
    rw [hF t, hF 0]
    linarith
  have hFe : F = fun t ↦ F 0 + ∫ s in (0 : ℝ)..t, h s * phi s := funext hF2
  have hFcont : Continuous F := by
    rw [hFe]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hφint.intervalIntegrable) 0)
  have hFd : ∀ᵐ t, HasDerivAt F (h t * phi t) t := by
    have hloc : LocallyIntegrable (fun s ↦ h s * phi s) volume := hφint.locallyIntegrable
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    rw [hFe]
    exact (ht 0).const_add (F 0)
  have hFτ : ∀ g, F (τ g) = B0070.normalCdf g := by
    intro g
    refine le_antisymm ?_ (le_cdf_quantile (B0070.normalCdf_mem_Ioo g))
    have hlt : ∀ t, t < τ g → F t ≤ B0070.normalCdf g := by
      intro t ht
      by_contra hc
      push Not at hc
      exact absurd (quantile_normalCdf_le_iff.2 hc.le) (not_le.2 ht)
    exact le_of_tendsto (hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio (τ g)) fun t ht ↦ hlt t ht)
  have hγac : γ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hνac : ν ≪ volume := (withDensity_absolutelyContinuous γ _).trans hγac
  have hT2 : ∀ᵐ g ∂γ, HasDerivAt F (h (τ g) * phi (τ g)) (τ g) := by
    have h2 : ∀ᵐ t ∂ν, HasDerivAt F (h t * phi t) t := hνac.ae_le hFd
    rw [← hmap] at h2
    exact ae_of_ae_map hτm.aemeasurable h2
  have hT3 : ∀ᵐ g ∂γ, HasDerivAt τ (deriv τ g) g :=
    hγac.ae_le (hτmono.ae_differentiableAt.mono fun g hg ↦ hg.hasDerivAt)
  have hT4 : ∀ᵐ g ∂γ, h (τ g) * phi (τ g) * deriv τ g = phi g := by
    filter_upwards [hT2, hT3] with g h2 h3
    have hc := h2.comp g h3
    have hΦ : HasDerivAt (F ∘ τ) (phi g) g := by
      have e : F ∘ τ = B0070.normalCdf := funext hFτ
      rw [e]
      exact B0070.hasDerivAt_normalCdf g
    exact hc.unique hΦ
  have hlog : ∀ᵐ g ∂γ, τ g ^ 2 - g ^ 2 + 2 - 2 * deriv τ g ≤ 2 * log (h (τ g)) := by
    filter_upwards [hT4] with g hg
    have hd0 : 0 ≤ deriv τ g := hτmono.deriv_nonneg
    have hpos : 0 < h (τ g) * phi (τ g) * deriv τ g := hg ▸ phi_pos g
    have hh : 0 < h (τ g) := by
      rcases (h0 (τ g)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hpos
        simp at hpos
    have hdp : 0 < deriv τ g := by
      rcases hd0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hpos
        simp at hpos
    have e : log (h (τ g)) + log (phi (τ g)) + log (deriv τ g) = log (phi g) := by
      rw [← log_mul hh.ne' (phi_pos _).ne', ← log_mul (mul_pos hh (phi_pos _)).ne' hdp.ne', hg]
    rw [log_phi, log_phi] at e
    have := log_le_sub_one_of_pos hdp
    linarith
  have hlm : Measurable fun t ↦ log (h t) := measurable_log.comp hm
  have hD : ∫ t, h t * log (h t) ∂γ = ∫ g, log (h (τ g)) ∂γ := by
    rw [← hνint (fun t ↦ log (h t)), ← hmap,
      integral_map hτm.aemeasurable
        hlm.aestronglyMeasurable]
  have hlogint : Integrable (fun g ↦ log (h (τ g))) γ := by
    have hl : Integrable (fun t ↦ log (h t)) ν := by
      rw [hνintg]
      refine (integrable_const (1 + C ^ 2)).mono'
        (hm.mul (measurable_log.comp hm)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_mul_log_le (h0 t) (hC t)
    rw [← hmap, integrable_map_measure
      hlm.aestronglyMeasurable
      hτm.aemeasurable] at hl
    exact hl
  have hlow : ∫ g, (τ g ^ 2 - g ^ 2 + 2 - 2 * deriv τ g) ∂γ ≤ ∫ g, 2 * log (h (τ g)) ∂γ :=
    integral_mono_ae (((hτ2.sub hsqγ).add (integrable_const 2)).sub (hdint.const_mul 2))
      (hlogint.const_mul 2) hlog
  have e1 : ∫ g, (τ g ^ 2 - g ^ 2 + 2 - 2 * deriv τ g) ∂γ =
      ∫ g, τ g ^ 2 ∂γ - ∫ g, g ^ 2 ∂γ + 2 - 2 * ∫ g, deriv τ g ∂γ := by
    rw [integral_sub (f := fun g ↦ τ g ^ 2 - g ^ 2 + 2)
        ((hτ2.sub hsqγ).add (integrable_const 2)) (hdint.const_mul 2),
      integral_add (f := fun g ↦ τ g ^ 2 - g ^ 2) (hτ2.sub hsqγ) (integrable_const 2),
      integral_sub hτ2 hsqγ, integral_const, integral_const_mul, hγ]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have e2 : ∫ g, (τ g - g) ^ 2 ∂γ =
      ∫ g, τ g ^ 2 ∂γ - 2 * ∫ g, g * τ g ∂γ + ∫ g, g ^ 2 ∂γ := by
    have h2 : ∀ g, (τ g - g) ^ 2 = τ g ^ 2 - 2 * (g * τ g) + g ^ 2 := fun g ↦ by ring
    simp_rw [h2]
    rw [integral_add (f := fun g ↦ τ g ^ 2 - 2 * (g * τ g)) (hτ2.sub (hgτ.const_mul 2)) hsqγ,
      integral_sub hτ2 (hgτ.const_mul 2), integral_const_mul]
  rw [integral_const_mul, e1] at hlow
  rw [hD, e2]
  linarith [hg2, hdle]

end B0124
