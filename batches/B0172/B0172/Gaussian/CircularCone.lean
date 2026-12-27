module

public import B0172.Gaussian.Cone
public import B0172.Normal.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set Metric WithLp
open scoped RealInnerProductSpace ENNReal

theorem lintegral_volumeIoiPow {h : ℝ → ℝ≥0∞} (hh : Measurable h) (m : ℕ) :
    ∫⁻ r, h r.1 ∂Measure.volumeIoiPow m = ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ m) * h r := by
  have hf : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ m) :=
    (measurable_subtype_coe.pow_const m).ennreal_ofReal
  have h1 := lintegral_withDensity_eq_lintegral_mul
    (Measure.comap Subtype.val (volume : Measure ℝ)) hf (hh.comp measurable_subtype_coe)
  rw [Measure.volumeIoiPow]
  refine h1.trans ?_
  exact lintegral_subtype_comap measurableSet_Ioi (fun r ↦ ENNReal.ofReal (r ^ m) * h r)

theorem lintegral_norm_euclideanSpace_three {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 3), h ‖y‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
        ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * h r := by
  have := setLIntegral_norm_of_cone (n := 3) (by norm_num) MeasurableSet.univ
    (fun _ _ _ _ ↦ mem_univ _) hh
  rw [Measure.restrict_univ, preimage_univ, finrank_euclideanSpace_fin,
    lintegral_volumeIoiPow hh] at this
  exact this

theorem norm_toLp_fin_four (v : Fin 4 → ℝ) :
    ‖(toLp 2 v : EuclideanSpace ℝ (Fin 4))‖ =
      √(v 0 ^ 2 + ‖(toLp 2 (fun j : Fin 3 ↦ v ((0 : Fin 4).succAbove j)) :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt, Fin.sum_univ_succAbove _ 0]
  · simp only [Real.norm_eq_abs, sq_abs]
  · positivity

theorem lintegral_euclideanSpace_four {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), F (x 0) ‖x‖ =
      ∫⁻ t, ∫⁻ y : EuclideanSpace ℝ (Fin 3), F t √(t ^ 2 + ‖y‖ ^ 2) := by
  have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
      √(p.1 ^ 2 + ‖(toLp 2 p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) :=
    (continuous_fst.pow 2 |>.add
      (((PiLp.continuous_toLp 2 _).comp continuous_snd).norm.pow 2)).sqrt
  calc ∫⁻ x : EuclideanSpace ℝ (Fin 4), F (x 0) ‖x‖ =
        ∫⁻ v : Fin 4 → ℝ, F (v 0) ‖(toLp 2 v : EuclideanSpace ℝ (Fin 4))‖ :=
      ((PiLp.volume_preserving_toLp (Fin 4)).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x ↦ F (x 0) ‖x‖)).symm
    _ = ∫⁻ v : Fin 4 → ℝ, (fun p : ℝ × (Fin 3 → ℝ) ↦
          F p.1 √(p.1 ^ 2 + ‖(toLp 2 p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0 v) := by
      refine lintegral_congr fun v ↦ ?_
      rw [norm_toLp_fin_four]
      rfl
    _ = ∫⁻ p : ℝ × (Fin 3 → ℝ),
          F p.1 √(p.1 ^ 2 + ‖(toLp 2 p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (3 + 1) ↦ ℝ) 0).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)
        (fun p : ℝ × (Fin 3 → ℝ) ↦
          F p.1 √(p.1 ^ 2 + ‖(toLp 2 p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 2))
    _ = ∫⁻ t, ∫⁻ w : Fin 3 → ℝ,
          F t √(t ^ 2 + ‖(toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hF.comp (measurable_fst.prodMk hc.measurable)).aemeasurable
    _ = _ := by
      refine lintegral_congr fun t ↦ ?_
      exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun y ↦ F t √(t ^ 2 + ‖y‖ ^ 2))

theorem lintegral_euclideanSpace_four_polar {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4), F (x 0) ‖x‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
        ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 *
          ((Ioi 0).indicator (fun r ↦ ENNReal.ofReal (r ^ 2)) (q.1 * cos q.2) *
            F (q.1 * sin q.2) q.1) := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ
  have hσ : σ ≠ ∞ := measure_ne_top _ _
  set f : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    (Ioi 0).indicator (fun r ↦ ENNReal.ofReal (r ^ 2)) p.1 * F p.2 √(p.1 ^ 2 + p.2 ^ 2) with hf
  have hsq : Continuous fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hfm : Measurable f :=
    (((measurable_id.pow_const 2).ennreal_ofReal.indicator measurableSet_Ioi).comp
      measurable_fst).mul (hF.comp (measurable_snd.prodMk hsq.measurable))
  rw [lintegral_euclideanSpace_four hF]
  calc
    ∫⁻ t, ∫⁻ y : EuclideanSpace ℝ (Fin 3), F t √(t ^ 2 + ‖y‖ ^ 2) =
        ∫⁻ t, σ * ∫⁻ r, f (r, t) := by
      refine lintegral_congr fun t ↦ ?_
      have hm : Measurable fun r : ℝ ↦ F t √(t ^ 2 + r ^ 2) :=
        hF.comp (measurable_const.prodMk (by fun_prop))
      rw [lintegral_norm_euclideanSpace_three hm, ← lintegral_indicator measurableSet_Ioi]
      congr 1
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · simp only [hf, indicator_of_mem hr]
        rw [add_comm (t ^ 2)]
      · simp only [hf, indicator_of_notMem hr, zero_mul]
    _ = σ * ∫⁻ p, f p := by
      rw [lintegral_const_mul' _ _ hσ, Measure.volume_eq_prod, lintegral_prod_symm _
        hfm.aemeasurable]
    _ = _ := by
      rw [← lintegral_comp_polarCoord_symm f]
      congr 1
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ ?_
      have hq1 : 0 < q.1 := hq.1
      have hr : √((q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2) = q.1 := by
        rw [show (q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2 = q.1 ^ 2 * (sin q.2 ^ 2 + cos q.2 ^ 2)
          by ring, sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hq1.le]
      simp only [hf, polarCoord_symm_apply, smul_eq_mul, hr]


theorem lintegral_euclideanSpace_four_cone {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) (j : ℕ)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 4),
        (if sin a * ‖x‖ ≤ x 0 then ENNReal.ofReal (x 0 ^ j) * G ‖x‖ else 0) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
        ((∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + j)) * G ρ) *
          ENNReal.ofReal (∫ θ in a..π / 2, cos θ ^ 2 * sin θ ^ j)) := by
  have hF : Measurable (Function.uncurry fun t ρ : ℝ ↦
      if sin a * ρ ≤ t then ENNReal.ofReal (t ^ j) * G ρ else 0) :=
    Measurable.ite (measurableSet_le (measurable_const.mul measurable_snd) measurable_fst)
      ((measurable_fst.pow_const j).ennreal_ofReal.mul (hG.comp measurable_snd)) measurable_const
  have h := lintegral_euclideanSpace_four_polar hF
  simp only at h
  rw [h]
  congr 1
  have hpt : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 *
      ((Ioi 0).indicator (fun r ↦ ENNReal.ofReal (r ^ 2)) (q.1 * cos q.2) *
        (if sin a * q.1 ≤ q.1 * sin q.2 then ENNReal.ofReal ((q.1 * sin q.2) ^ j) * G q.1
          else 0)) =
      ENNReal.ofReal (q.1 ^ (3 + j)) * G q.1 *
        (Ico a (π / 2)).indicator (fun θ ↦ ENNReal.ofReal (cos θ ^ 2 * sin θ ^ j)) q.2 := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hρ' : 0 < ρ := hρ
    have hθ1 : -π < θ := hθ.1
    have hθ2 : θ < π := hθ.2
    by_cases hθ' : θ ∈ Ico a (π / 2)
    · have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ'.1], hθ'.2⟩
      have hsin : sin a ≤ sin θ :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ'.2.le hθ'.1
      rw [indicator_of_mem (show ρ * cos θ ∈ Ioi 0 from mul_pos hρ' hcos),
        ite_eq_left (show sin a * ρ ≤ ρ * sin θ by nlinarith), indicator_of_mem hθ']
      have e1 : ENNReal.ofReal ρ * (ENNReal.ofReal ((ρ * cos θ) ^ 2) *
          (ENNReal.ofReal ((ρ * sin θ) ^ j) * G ρ)) =
          ENNReal.ofReal (ρ * (ρ * cos θ) ^ 2 * (ρ * sin θ) ^ j) * G ρ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hρ'.le (sq_nonneg _)), ENNReal.ofReal_mul hρ'.le]
        ring
      have e2 : ENNReal.ofReal (ρ ^ (3 + j)) * G ρ * ENNReal.ofReal (cos θ ^ 2 * sin θ ^ j) =
          ENNReal.ofReal (ρ ^ (3 + j) * (cos θ ^ 2 * sin θ ^ j)) * G ρ := by
        rw [ENNReal.ofReal_mul (pow_nonneg hρ'.le _)]
        ring
      rw [e1, e2]
      congr 2
      ring
    · rw [indicator_of_notMem hθ', mul_zero]
      by_cases hcos : 0 < cos θ
      · have hθ3 : θ < π / 2 := by
          by_contra hc
          push Not at hc
          exact absurd (cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [pi_pos]))
            (not_le.2 hcos)
        have hθ4 : -(π / 2) < θ := by
          by_contra hc
          push Not at hc
          have := cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith) (by linarith [pi_pos])
          rw [cos_neg] at this
          linarith
        have hlt : θ < a := by
          by_contra hc
          push Not at hc
          exact hθ' ⟨hc, hθ3⟩
        have hsin : sin θ < sin a := sin_lt_sin_of_lt_of_le_pi_div_two hθ4.le ha1 hlt
        rw [ite_eq_right (show ¬ (sin a * ρ ≤ ρ * sin θ) from not_le.2 (by nlinarith)), mul_zero,
          mul_zero]
      · push Not at hcos
        rw [indicator_of_notMem (show ρ * cos θ ∉ Ioi 0 from fun h' ↦ by
          have h'' : 0 < ρ * cos θ := h'
          nlinarith), zero_mul, mul_zero]
  have hsub : Ico a (π / 2) ⊆ Ioo (-π) π := fun θ hθ ↦
    ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hg : Continuous fun θ : ℝ ↦ cos θ ^ 2 * sin θ ^ j := by fun_prop
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq ↦ hpt q hq,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun ρ ↦ ENNReal.ofReal (ρ ^ (3 + j)) * G ρ)
      (g := (Ico a (π / 2)).indicator fun θ ↦ ENNReal.ofReal (cos θ ^ 2 * sin θ ^ j))
      ((measurable_id.pow_const _).ennreal_ofReal.mul hG).aemeasurable
      ((hg.measurable.ennreal_ofReal.indicator measurableSet_Ico).aemeasurable)]
  congr 1
  rw [setLIntegral_indicator measurableSet_Ico, inter_eq_left.2 hsub,
    intervalIntegral.integral_of_le ha1, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc.mono_set Ico_subset_Icc_self)]
  refine (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun θ hθ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])) j)

theorem lintegral_stdGaussian_four_cone {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) (j : ℕ) :
    ∫⁻ x in {x | sin a * ‖x‖ ≤ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), x⟫},
        ENNReal.ofReal (⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), x⟫ ^ j)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
        ((∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + j)) *
            ENNReal.ofReal (((√(2 * π)) ^ 4)⁻¹ * exp (-ρ ^ 2 / 2))) *
          ENNReal.ofReal (∫ θ in a..π / 2, cos θ ^ 2 * sin θ ^ j)) := by
  set e₀ := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hC := measurableSet_setOf_mul_norm_le_inner e₀ (sin a)
  have hc0 : Continuous fun r : ℝ ↦ ((√(2 * π)) ^ 4)⁻¹ * exp (-r ^ 2 / 2) := by fun_prop
  have hx : ∀ x : EuclideanSpace ℝ (Fin 4), ⟪e₀, x⟫ = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_single_left]
  rw [stdGaussian_eq_withDensity, setLIntegral_withDensity_eq_setLIntegral_mul _
    continuous_gaussianDensity.measurable.ennreal_ofReal
    (g := fun x ↦ ENNReal.ofReal (⟪e₀, x⟫ ^ j))
    (((continuous_const.inner continuous_id).pow j).measurable.ennreal_ofReal) hC,
    ← lintegral_indicator hC,
    ← lintegral_euclideanSpace_four_cone ha0 ha1 j hc0.measurable.ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_
  by_cases h : sin a * ‖x‖ ≤ x 0
  · rw [indicator_of_mem (show sin a * ‖x‖ ≤ ⟪e₀, x⟫ by rw [hx]; exact h), ite_eq_left h,
      Pi.mul_apply, hx]
    exact mul_comm _ _
  · rw [indicator_of_notMem (show ¬ sin a * ‖x‖ ≤ ⟪e₀, x⟫ by rw [hx]; exact h), ite_eq_right h]

theorem integral_cos_sq_mul_sin :
    ∀ a : ℝ, ∫ θ in a..π / 2, cos θ ^ 2 * sin θ ^ 1 = cos a ^ 3 / 3 := by
  intro a
  have hd : ∀ θ ∈ uIcc a (π / 2),
      HasDerivAt (fun θ ↦ -(cos θ ^ 3) / 3) (cos θ ^ 2 * sin θ ^ 1) θ := fun θ _ ↦ by
    have := ((hasDerivAt_cos θ).pow 3).neg.div_const 3
    convert this using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ : ℝ ↦ cos θ ^ 2 * sin θ ^ 1).intervalIntegrable _ _)]
  simp only [cos_pi_div_two]
  ring

theorem integral_cos_sq_pi_div_two (a : ℝ) :
    ∫ θ in a..π / 2, cos θ ^ 2 = (π / 2 - a - sin a * cos a) / 2 := by
  rw [integral_cos_sq, cos_pi_div_two, sin_pi_div_two]
  ring

theorem stdGaussian_real_circularCone_single {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).real
        {x | sin a * ‖x‖ ≤ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), x⟫} =
      (π / 2 - a - sin a * cos a) / π := by
  set e₀ := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hform : ∀ b : ℝ, 0 ≤ b → b ≤ π / 2 →
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | sin b * ‖x‖ ≤ ⟪e₀, x⟫} =
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
          ∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + 0)) *
            ENNReal.ofReal (((√(2 * π)) ^ 4)⁻¹ * exp (-ρ ^ 2 / 2))).toReal *
          ((π / 2 - b - sin b * cos b) / 2) := by
    intro b hb0 hb1
    have h := lintegral_stdGaussian_four_cone hb0 hb1 0
    simp only [pow_zero, ENNReal.ofReal_one, setLIntegral_one, mul_one] at h
    have hI : 0 ≤ ∫ θ in b..π / 2, cos θ ^ 2 := by
      rw [integral_cos_sq_pi_div_two]
      have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb1⟩
      have h2 : sin b * cos b ≤ π / 2 - b := by
        have h3 := sin_le (show 0 ≤ π / 2 - b by linarith)
        rw [sin_pi_div_two_sub] at h3
        have h5 := sin_le_one b
        nlinarith [mul_nonneg (sub_nonneg.2 h5) this]
      linarith
    rw [measureReal_def, h, ← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
      integral_cos_sq_pi_div_two]
  have ha := hform a ha0 ha1
  have h0 := hform 0 le_rfl (by linarith [pi_pos])
  have hhalf : (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | sin 0 * ‖x‖ ≤ ⟪e₀, x⟫} =
      1 / 2 := by
    have he : ‖e₀‖ = 1 := by simp [e₀]
    have hs : {x : EuclideanSpace ℝ (Fin 4) | sin 0 * ‖x‖ ≤ ⟪e₀, x⟫} = {x | 0 ≤ ⟪e₀, x⟫} := by
      ext x
      simp
    rw [hs, stdGaussian_real_inner_Ici he, normalCdf_zero]
    norm_num
  set K := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + 0)) *
      ENNReal.ofReal (((√(2 * π)) ^ 4)⁻¹ * exp (-ρ ^ 2 / 2))).toReal
  rw [hhalf, sin_zero, cos_zero] at h0
  have hK : K * π = 2 := by linarith
  rw [ha, eq_div_iff pi_ne_zero]
  linear_combination ((π / 2 - a - sin a * cos a) / 2) * hK

theorem setIntegral_inner_circularCone_single {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    ∫ x in {x | sin a * ‖x‖ ≤ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), x⟫},
        ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) =
      phi 0 * cos a ^ 3 := by
  set e₀ := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hform : ∀ b : ℝ, 0 ≤ b → b ≤ π / 2 →
      ∫ x in {x | sin b * ‖x‖ ≤ ⟪e₀, x⟫}, ⟪e₀, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) =
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
          ∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + 1)) *
            ENNReal.ofReal (((√(2 * π)) ^ 4)⁻¹ * exp (-ρ ^ 2 / 2))).toReal *
          (cos b ^ 3 / 3) := by
    intro b hb0 hb1
    have hC := measurableSet_setOf_mul_norm_le_inner e₀ (sin b)
    have h := lintegral_stdGaussian_four_cone hb0 hb1 1
    simp only [pow_one] at h
    have hnn : 0 ≤ᵐ[(stdGaussian (EuclideanSpace ℝ (Fin 4))).restrict
        {x | sin b * ‖x‖ ≤ ⟪e₀, x⟫}] fun x ↦ ⟪e₀, x⟫ := by
      refine (ae_restrict_iff' hC).2 (ae_of_all _ fun x hx ↦ ?_)
      have hx' : sin b * ‖x‖ ≤ ⟪e₀, x⟫ := hx
      have := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [pi_pos])
      exact le_trans (mul_nonneg this (norm_nonneg x)) hx'
    have hJ : 0 ≤ cos b ^ 3 / 3 :=
      div_nonneg (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb1⟩) 3) (by norm_num)
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (integrable_inner_stdGaussian e₀).aestronglyMeasurable.restrict, h, ← mul_assoc,
      ENNReal.toReal_mul]
    have hJ' := integral_cos_sq_mul_sin b
    simp only [pow_one] at hJ'
    rw [hJ', ENNReal.toReal_ofReal hJ]
  have ha := hform a ha0 ha1
  have h0 := hform 0 le_rfl (by linarith [pi_pos])
  have hphi : ∫ x in {x | sin 0 * ‖x‖ ≤ ⟪e₀, x⟫}, ⟪e₀, x⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) = phi 0 := by
    have he : ‖e₀‖ = 1 := by simp [e₀]
    have hs : {x : EuclideanSpace ℝ (Fin 4) | sin 0 * ‖x‖ ≤ ⟪e₀, x⟫} = {x | 0 ≤ ⟪e₀, x⟫} := by
      ext x
      simp
    rw [hs, setIntegral_inner_Ici_inner he]
  set K := ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ *
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (3 + 1)) *
      ENNReal.ofReal (((√(2 * π)) ^ 4)⁻¹ * exp (-ρ ^ 2 / 2))).toReal
  rw [hphi, cos_zero] at h0
  rw [ha]
  linear_combination (-(cos a ^ 3)) * h0

theorem exists_linearIsometryEquiv_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e f : E} (h : ‖e‖ = ‖f‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R e = f :=
  ⟨(ℝ ∙ (e - f))ᗮ.reflection, Submodule.reflection_sub h⟩

theorem stdGaussian_real_circularCone {e : EuclideanSpace ℝ (Fin 4)} (he : ‖e‖ = 1) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).real {x | sin a * ‖x‖ ≤ ⟪e, x⟫} =
      (π / 2 - a - sin a * cos a) / π := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_apply_eq
    (e := e) (f := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (by simp [he])
  have hmp : MeasurePreserving R (stdGaussian (EuclideanSpace ℝ (Fin 4)))
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) := ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hs : {x | sin a * ‖x‖ ≤ ⟪e, x⟫} =
      R ⁻¹' {y | sin a * ‖y‖ ≤ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), y⟫} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, ← hR, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map]
  rw [hs, hmp.measureReal_preimage
    (measurableSet_setOf_mul_norm_le_inner _ _).nullMeasurableSet,
    stdGaussian_real_circularCone_single ha0 ha1]

theorem setIntegral_inner_circularCone {e : EuclideanSpace ℝ (Fin 4)} (he : ‖e‖ = 1) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    ∫ x in {x | sin a * ‖x‖ ≤ ⟪e, x⟫}, ⟪e, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin 4)) =
      phi 0 * cos a ^ 3 := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_apply_eq
    (e := e) (f := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (by simp [he])
  have hmp : MeasurePreserving R (stdGaussian (EuclideanSpace ℝ (Fin 4)))
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) := ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hs : {x | sin a * ‖x‖ ≤ ⟪e, x⟫} =
      R ⁻¹' {y | sin a * ‖y‖ ≤ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), y⟫} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, ← hR, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map]
  have hi : ∀ x, ⟪e, x⟫ = ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), R x⟫ := fun x ↦ by
    rw [← hR, LinearIsometryEquiv.inner_map_map]
  rw [hs]
  simp_rw [hi]
  rw [hmp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun y ↦ ⟪EuclideanSpace.single (0 : Fin 4) (1 : ℝ), y⟫),
    setIntegral_inner_circularCone_single ha0 ha1]

end B0172
