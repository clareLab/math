module

public import B0049.Comparison.NotMem

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem setIntegral_mills_lt_of_notMem {F : Set H} (hFc : IsClosed F)
    (hFconv : Convex ℝ F) (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < √(π / 2)) (ha : 0 < stdGaussian H F) (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫)
    (hb' : stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0) (hvF : v ∉ F)
    (hfoc : ∀ z : H, ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H = 0) :
    ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H <
      (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
  have hFm : MeasurableSet F := hFc.measurableSet
  have hall0 : ¬ ∀ y ∈ F, ⟪v, y⟫ = 0 := by
    intro hall
    have hset : {y ∈ F | ⟪v, y⟫ = 0} = F := by
      ext y
      simp only [mem_sep_iff, and_iff_left_iff_imp]
      exact hall y
    rw [hset] at hb'
    exact ha.ne' hb'
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hall0 fun y _ ↦ inner_zero_left y
  have hL : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set e := ‖v‖⁻¹ • v with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
  have hepos : ∀ y ∈ F, 0 ≤ ⟪e, y⟫ := fun y hy ↦ by
    rw [hedef, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hL.le) (hb y hy)
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero ha.ne'
  have h0F : (0 : H) ∈ F := by simpa using hFcone y₀ hy₀ 0 le_rfl
  obtain ⟨w, -, hwv, hwF⟩ := exists_separating hFc hFconv h0F hFcone hvF
  set r := ⟪w, v⟫ / ‖v‖ ^ 2 with hr
  have hr0 : r < 0 := div_neg_of_neg_of_pos hwv (by positivity)
  set w' := w - r • v with hw'
  have hw'v : ⟪v, w'⟫ = 0 := by
    have h : ⟪v, w'⟫ = ⟪w, v⟫ - r * ‖v‖ ^ 2 := by
      rw [hw', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
    rw [h, hr, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne'), sub_self]
  have hw'F : ∀ y ∈ F, 0 ≤ ⟪w', y⟫ := by
    intro y hy
    rw [hw', inner_sub_left, real_inner_smul_left]
    nlinarith [mul_nonneg (neg_nonneg.2 hr0.le) (hb y hy), hwF y hy]
  have hw'0 : w' ≠ 0 := by
    intro h0
    refine hall0 fun y hy ↦ ?_
    have h1 := hwF y hy
    rw [hw'] at h0
    have hw : w = r • v := sub_eq_zero.1 h0
    rw [hw, real_inner_smul_left] at h1
    exact le_antisymm (by nlinarith [hb y hy]) (hb y hy)
  have hw'n : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
  set e₂ := ‖w'‖⁻¹ • w' with he₂def
  have he₂ : ‖e₂‖ = 1 := by
    rw [he₂def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'n.ne']
  have he₂F : ∀ y ∈ F, 0 ≤ ⟪e₂, y⟫ := fun y hy ↦ by
    rw [he₂def, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 hw'n.le) (hw'F y hy)
  have hee₂ : ⟪e, e₂⟫ = 0 := by
    rw [hedef, he₂def, real_inner_smul_left, real_inner_smul_right, hw'v, mul_zero, mul_zero]
  have hbF := measure_le_norm_setIntegral hFc hFconv hFcone ha he he₂ hee₂ hepos he₂F
  have hM0 : 0 < (stdGaussian H F).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hid : Integrable (fun y : H ↦ y) ((stdGaussian H).restrict F) :=
    (IsGaussian.integrable_id (μ := stdGaussian H)).integrableOn
  obtain ⟨M0, hM0def⟩ : ∃ M0, (stdGaussian H F).toReal = M0 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, ∫ y in F, y ∂stdGaussian H = b := ⟨_, rfl⟩
  rw [hM0def] at hM0 hbF ⊢
  rw [hbdef] at hbF
  have hinner_b : ∀ z : H, ∫ y in F, ⟪z, y⟫ ∂stdGaussian H = ⟪z, b⟫ := fun z ↦ by
    rw [integral_inner hid z, hbdef]
  have hb0 : 0 < ‖b‖ := lt_of_lt_of_le hM0 hbF
  obtain ⟨β, hβdef⟩ : ∃ β, ‖b‖ / M0 = β := ⟨_, rfl⟩
  have hβ : 1 ≤ β := by
    rw [← hβdef]
    exact (one_le_div hM0).2 hbF
  have hβ0 : 0 < β := by linarith
  have hbβ : ‖b‖ = β * M0 := by rw [← hβdef, div_mul_cancel₀ _ hM0.ne']
  set ê := ‖b‖⁻¹ • b with hêdef
  have hê : ‖ê‖ = 1 := by
    rw [hêdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
  have hêF : ∀ y ∈ F, 0 ≤ ⟪ê, y⟫ := fun y hy ↦ by
    have h := inner_moment_nonneg hFc hFconv hFcone hy
    rw [hbdef] at h
    rw [hêdef, real_inner_smul_left, real_inner_comm]
    exact mul_nonneg (inv_nonneg.2 hb0.le) h
  have hêb : ⟪ê, b⟫ = ‖b‖ := by
    rw [hêdef, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hb0.ne', one_mul]
  have hZ : ∫ t, phi t * sectionMass F ê t = M0 := by
    rw [← hM0def]
    exact (section_mass hFc hê).symm
  have hm1 : ∫ t, t * (phi t * sectionMass F ê t) = β * M0 := by
    have h := section_moments hFc hê 1
    simp only [pow_one] at h
    rw [← h, hinner_b, hêb, hbβ]
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ : ∃ l ∈ Icc (0 : ℝ) 0.482, truncMean l = 1 := by
    have hκ := sqrt_pi_div_two_bounds
    have h0 : truncMean 0 ≤ 1 := by
      rw [truncMean_zero, div_le_one sqrt_pi_div_two_pos]
      linarith [hκ.1]
    exact intermediate_value_Icc (by norm_num) continuous_truncMean.continuousOn
      ⟨h0, one_lt_truncMean.le⟩
  have hm2 := moment_two_le_truncMean (logConcave_sectionMass hFconv hFc ê) (sectionMass_le_one F ê)
    (fun t ht ↦ sectionMass_neg hê hêF ht) hM0 hZ hβ hm1 hl
  have hA : ∫ y in F, ⟪ê, y⟫ ^ 2 ∂stdGaussian H ≤ β ^ 2 * (1 + l) * M0 := by
    rw [section_moments hFc hê 2]
    exact hm2
  have hI : ∀ z : H, ∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H = c * ⟪z, b⟫ := by
    intro z
    have h := hfoc z
    have e : ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H =
        (∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H) - c * ∫ y in F, ⟪z, y⟫ ∂stdGaussian H := by
      calc ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H
          = ∫ y in F, (⟪v, y⟫ * ⟪z, y⟫ - c * ⟪z, y⟫) ∂stdGaussian H :=
            integral_congr_ae (ae_of_all _ fun y ↦ by beta_reduce; ring)
        _ = (∫ y in F, ⟪v, y⟫ * ⟪z, y⟫ ∂stdGaussian H) -
            c * ∫ y in F, ⟪z, y⟫ ∂stdGaussian H := by
            rw [integral_sub (integrable_inner_mul_inner v z).integrableOn
              ((integrable_inner_stdGaussian z).integrableOn.const_mul c), integral_const_mul]
    rw [e, hinner_b] at h
    linarith
  have hTT : ∫ y in F, ⟪v, y⟫ ^ 2 ∂stdGaussian H = c * ⟪v, b⟫ := by
    rw [← hI v]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by beta_reduce; ring)
  have hTê : ∫ y in F, ⟪v, y⟫ * ⟪ê, y⟫ ∂stdGaussian H = c * ‖b‖ := by
    rw [hI ê, hêb]
  have hX : 0 ≤ ⟪v, b⟫ := by
    rw [← hinner_b v]
    exact setIntegral_nonneg hFm fun y hy ↦ hb y hy
  have hcs := sq_integral_mul_le (μ := (stdGaussian H).restrict F) (f := fun y ↦ ⟪v, y⟫)
    (g := fun y ↦ ⟪ê, y⟫) (integrable_inner_pow v 2).integrableOn
    (integrable_inner_pow ê 2).integrableOn (integrable_inner_mul_inner v ê).integrableOn
  beta_reduce at hcs
  rw [hTê, hTT] at hcs
  have hkey : c * M0 ≤ (1 + l) * ⟪v, b⟫ := by
    have h1 : (c * ‖b‖) ^ 2 ≤ c * ⟪v, b⟫ * (β ^ 2 * (1 + l) * M0) :=
      hcs.trans (mul_le_mul_of_nonneg_left hA (mul_nonneg hc0.le hX))
    rw [hbβ] at h1
    have hpos : 0 < c * β ^ 2 * M0 := mul_pos (mul_pos hc0 (pow_pos hβ0 2)) hM0
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [h1]
  have hTpos : ∀ᵐ y ∂(stdGaussian H).restrict F, 0 < ⟪v, y⟫ := by
    have h1 : ∀ᵐ y ∂stdGaussian H, y ∈ F → ⟪v, y⟫ ≠ 0 := by
      rw [ae_iff]
      convert hb' using 2
      ext y
      simp
    filter_upwards [(ae_restrict_iff' hFm).2 h1, ae_restrict_mem hFm] with y h1 h2
    exact lt_of_le_of_ne (hb y h2) (Ne.symm h1)
  have hψm : Measurable (fun t : ℝ ↦ mills (max t 0)) :=
    antitone_mills.measurable.comp (measurable_id.max measurable_const)
  have hmills : Integrable (fun y ↦ mills (max ⟪v, y⟫ 0)) (stdGaussian H) := by
    refine Integrable.of_bound
      (hψm.comp (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (√(π / 2)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mills_pos _).le]
    exact mills_le (le_max_right _ _)
  have hjen_int : Integrable (fun y ↦ ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫))
      ((stdGaussian H).restrict F) := by
    refine ((integrable_const (√(π / 2))).sub hmills.integrableOn).congr ?_
    filter_upwards [hTpos] with y hy
    have := hy.ne'
    simp only [Pi.sub_apply]
    rw [max_eq_left hy.le]
    field_simp
  have hmom : ∫ y in F, ⟪v, y⟫ ^ 2 ∂stdGaussian H = c * ∫ y in F, ⟪v, y⟫ ∂stdGaussian H := by
    rw [hTT, hinner_b v]
  have hjen := sizeBiased_jensen (ν := (stdGaussian H).restrict F) (T := fun y ↦ ⟪v, y⟫)
    convexOn_sqrt_pi_div_two_sub_mills_div hc0 hTpos (integrable_inner_stdGaussian v).integrableOn
    (integrable_inner_pow v 2).integrableOn hjen_int hmom
  beta_reduce at hjen
  have hR : ∫ y in F, ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫) ∂stdGaussian H =
      √(π / 2) * M0 - ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H := by
    have e1 : ∫ y in F, ⟪v, y⟫ * ((√(π / 2) - mills ⟪v, y⟫) / ⟪v, y⟫) ∂stdGaussian H =
        ∫ y in F, (√(π / 2) - mills (max ⟪v, y⟫ 0)) ∂stdGaussian H := by
      refine integral_congr_ae ?_
      filter_upwards [hTpos] with y hy
      have := hy.ne'
      rw [max_eq_left hy.le]
      field_simp
    have e2 : ∫ y in F, mills (max ⟪v, y⟫ 0) ∂stdGaussian H =
        ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H :=
      setIntegral_congr_fun hFm fun y hy ↦ by simp only [max_eq_left (hb y hy)]
    rw [e1, integral_sub (integrable_const _) hmills.integrableOn, e2, setIntegral_const,
      smul_eq_mul, measureReal_def, hM0def]
    ring
  rw [hinner_b v, hR] at hjen
  have hQ : millsDiffRatio c < 1 / 1.482 :=
    (millsDiffRatio_le hc0 hc1.le).trans_lt millsDiffRatio_sqrt_pi_div_two_lt
  have hD : 0 < √(π / 2) - mills c := sub_pos.2 (mills_lt_of_pos hc0)
  have hQD : millsDiffRatio c * (√(π / 2) - mills c) =
      √(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
    rw [millsDiffRatio, div_mul_cancel₀ _ hD.ne']
  have h4 : (√(π / 2) - ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1) * M0 <
      1 / 1.482 * (√(π / 2) - mills c) * M0 := by
    rw [← hQD]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hQ hD) hM0
  have h3 : (√(π / 2) - mills c) * M0 ≤ (√(π / 2) - mills c) / c * (1.482 * ⟪v, b⟫) := by
    have e : (√(π / 2) - mills c) * M0 = (√(π / 2) - mills c) / c * (c * M0) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hc0.ne']
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hD.le hc0.le)
    nlinarith [mul_le_mul_of_nonneg_right (show 1 + l ≤ 1.482 by linarith) hX]
  linarith [hjen, h3, h4]

end B0084
