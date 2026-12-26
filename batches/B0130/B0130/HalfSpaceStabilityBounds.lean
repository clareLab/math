module

public import B0130.TwoIntervals

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem noiseStability_halfSpace_single_eq (v : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ v) =
      normalCdf (-v) ^ 2 + ∫ r in (0 : ℝ)..ρ, bivariateNormalDensity r v := by
  have hq : 1 - normalCdf v ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [normalCdf_lt_one v], by linarith [normalCdf_pos v]⟩
  rw [noiseStability_halfSpace norm_single_zero v ⟨hρ0, hρ1⟩, halfSpaceNoiseStability_of_mem hq,
    ← normalCdf_neg, normalQuantile_normalCdf, bivariateNormalCdf]
  simp only [bivariateNormalDensity, neg_sq]

theorem noiseStability_halfSpace_single_sub (v : ℝ) {ρ ρ' : ℝ} (hρ0 : 0 ≤ ρ) (hρρ' : ρ ≤ ρ')
    (hρ1 : ρ' < 1) :
    noiseStability ρ' (halfSpace e₀ v) - noiseStability ρ (halfSpace e₀ v) =
      ∫ r in ρ..ρ', bivariateNormalDensity r v := by
  rw [noiseStability_halfSpace_single_eq v (hρ0.trans hρρ') hρ1,
    noiseStability_halfSpace_single_eq v hρ0 (hρρ'.trans_lt hρ1), add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_bivariateNormalDensity ⟨by linarith, hρ1⟩ v)
      (intervalIntegrable_bivariateNormalDensity ⟨by linarith, by linarith⟩ v)]

theorem tendsto_sqrt_one_sub_sq_nhdsGT :
    Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) (𝓝 1) (𝓝 (√(1 - 1 ^ 2))) :=
      ((continuous_const.sub (continuous_pow 2)).sqrt).tendsto 1
    rw [show √(1 - (1 : ℝ) ^ 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    exact Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])

theorem tendsto_div_sqrt_atTop {y v : ℝ} (h : v < y) :
    Tendsto (fun ρ ↦ (ρ * y - v) / √(1 - ρ ^ 2)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun ρ : ℝ ↦ ρ * y - v) (𝓝[<] 1) (𝓝 (1 * y - v)) :=
    (((continuous_id.mul continuous_const).sub continuous_const).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h2 := tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_one_sub_sq_nhdsGT
  simp only [div_eq_mul_inv]
  exact Tendsto.pos_mul_atTop (by linarith) h1 h2

theorem tendsto_noiseStability_halfSpace_single (v : ℝ) :
    Tendsto (fun ρ ↦ noiseStability ρ (halfSpace e₀ v)) (𝓝[<] 1) (𝓝 (1 - normalCdf v)) := by
  have hb := measurableSet_halfSpace e₀ v
  have hev : (fun ρ ↦ noiseStability ρ (halfSpace e₀ v)) =ᶠ[𝓝[<] 1]
      fun ρ ↦ ∫ x, (halfSpace e₀ v).indicator 1 x *
        normalCdf ((ρ * x 0 - v) / √(1 - ρ ^ 2)) ∂γ[1] := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    unfold noiseStability
    congr 1
    funext x
    rw [ornsteinUhlenbeck_indicator_halfSpace norm_single_zero v ⟨by linarith [hρ.1], hρ.2⟩ x,
      inner_single_zero]
  rw [← stdGaussian_real_halfSpace norm_single_zero v, ← integral_indicator_one hb]
  refine Tendsto.congr' hev.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun ρ ↦ ((measurable_one.indicator hb).mul
      (continuous_normalCdf.measurable.comp (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun ρ ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := normalCdf_nonneg ((ρ * x 0 - v) / √(1 - ρ ^ 2))
    have h2 := normalCdf_le_one ((ρ * x 0 - v) / √(1 - ρ ^ 2))
    by_cases hm : x ∈ halfSpace e₀ v
    · simp only [Set.indicator_of_mem hm, Pi.one_apply, one_mul]
      constructor <;> linarith
    · simp [Set.indicator_of_notMem hm]
  · have hnull : ∀ᵐ x ∂γ[1], x 0 ≠ v := by
      rw [ae_iff]
      have h := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin 1)) norm_single_zero v
      simp only [inner_single_zero] at h
      simpa only [ne_eq, not_not] using h
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have hx' : x ∉ halfSpace e₀ v := fun hm ↦
        absurd ((mem_halfSpace_single v x).1 hm) (not_le.2 h)
      simp only [Set.indicator_of_notMem hx', zero_mul]
      exact tendsto_const_nhds
    · have hx' : x ∈ halfSpace e₀ v := (mem_halfSpace_single v x).2 h.le
      simp only [Set.indicator_of_mem hx', Pi.one_apply, one_mul]
      exact tendsto_normalCdf_atTop.comp (tendsto_div_sqrt_atTop h)

theorem tendsto_integral_bivariateNormalDensity (v : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun ρ' ↦ ∫ r in ρ..ρ', bivariateNormalDensity r v) (𝓝[<] 1)
      (𝓝 ((1 - normalCdf v) - noiseStability ρ (halfSpace e₀ v))) := by
  refine ((tendsto_noiseStability_halfSpace_single v).sub_const _).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hρ1] with ρ' hρ'
  exact noiseStability_halfSpace_single_sub v hρ0 hρ'.1.le hρ'.2

theorem sqrt_one_sub_sq_eq {σ : ℝ} (hσ : σ ≤ 1) :
    √(1 - σ ^ 2) = √(1 - σ) * √(1 + σ) := by
  rw [show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring, Real.sqrt_mul (by linarith)]

theorem bivariateNormalDensity_le {v ρ σ : ℝ} (hρ0 : 0 ≤ ρ) (hρσ : ρ ≤ σ) (hσ1 : σ < 1) :
    bivariateNormalDensity σ v ≤ exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * (√(1 - σ))⁻¹ := by
  have hs : 0 < √(1 - σ) := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < √(1 + ρ) := Real.sqrt_pos.2 (by linarith)
  have hrσ : √(1 + ρ) ≤ √(1 + σ) := Real.sqrt_le_sqrt (by linarith)
  have hE : exp (-v ^ 2 / (1 + σ)) ≤ exp (-v ^ 2 / 2) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by linarith) (by linarith)
  unfold bivariateNormalDensity
  rw [← div_eq_mul_inv, div_div, sqrt_one_sub_sq_eq hσ1.le]
  have h2 : 0 ≤ 2 * π * √(1 - σ) := by positivity
  refine div_le_div₀ (exp_pos _).le hE (by positivity) ?_
  calc 2 * π * √(1 + ρ) * √(1 - σ) = 2 * π * √(1 - σ) * √(1 + ρ) := by ring
    _ ≤ 2 * π * √(1 - σ) * √(1 + σ) := mul_le_mul_of_nonneg_left hrσ h2
    _ = 2 * π * (√(1 - σ) * √(1 + σ)) := by ring

theorem exp_mul_one_sub_le {q σ : ℝ} (hq : 0 ≤ q) (hqσ : q ≤ σ) (hσ1 : σ < 1) :
    exp (-q / 2) * (1 - q * (1 - σ) / (2 * (1 + q))) ≤ exp (-q / (1 + σ)) := by
  have h1σ : 0 < 1 + σ := by linarith
  have h1q : 0 < 1 + q := by linarith
  have he : exp (-q / (1 + σ)) = exp (-q / 2) * exp (-q / (1 + σ) + q / 2) := by
    rw [← exp_add]
    ring_nf
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have ht : -q / (1 + σ) + q / 2 = -(q * (1 - σ)) / (2 * (1 + σ)) := by
    field_simp
    ring
  have h2 : q * (1 - σ) / (2 * (1 + σ)) ≤ q * (1 - σ) / (2 * (1 + q)) :=
    div_le_div_of_nonneg_left (mul_nonneg hq (by linarith)) (by linarith) (by linarith)
  have h3 := add_one_le_exp (-q / (1 + σ) + q / 2)
  rw [ht, neg_div] at h3
  rw [ht, neg_div]
  linarith

theorem one_add_mul_le {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ 1 - q) :
    1 + (1 - q) / (8 * (1 + q)) * w ≤ (1 - q * w / (2 * (1 + q))) * (1 + w / 4) := by
  have h1q : 0 < 1 + q := by linarith
  have e : (1 - q * w / (2 * (1 + q))) * (1 + w / 4) - (1 + (1 - q) / (8 * (1 + q)) * w) =
      w * (1 - q - q * w) / (8 * (1 + q)) := by
    field_simp
    ring
  have h : 0 ≤ w * (1 - q - q * w) / (8 * (1 + q)) :=
    div_nonneg (mul_nonneg hw0 (by nlinarith)) (by linarith)
  linarith

theorem one_add_mul_sqrt_le {σ : ℝ} (hσ1 : σ < 1) :
    (1 + (1 - σ) / 4) * √(1 + σ) ≤ √2 := by
  have h : (1 + (1 - σ) / 4) * √(1 + σ) = √((1 + (1 - σ) / 4) ^ 2 * (1 + σ)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [h]
  exact Real.sqrt_le_sqrt (by
    nlinarith [sq_nonneg (1 - σ), mul_nonneg (sub_nonneg.2 hσ1.le) (sq_nonneg (1 - σ))])

theorem bivariateNormalDensity_ge {v σ : ℝ} (hv1 : v ^ 2 < 1) (hσ : v ^ 2 ≤ σ) (hσ1 : σ < 1) :
    exp (-v ^ 2 / 2) / (2 * π * √2) *
        ((√(1 - σ))⁻¹ + (1 - v ^ 2) / (8 * (1 + v ^ 2)) * √(1 - σ)) ≤
      bivariateNormalDensity σ v := by
  have hq := sq_nonneg v
  have hσ0 : 0 ≤ σ := hq.trans hσ
  set s := √(1 - σ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 1 - σ := Real.sq_sqrt (by linarith)
  have hr : 0 < √(1 + σ) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √2 := by positivity
  set c := (1 - v ^ 2) / (8 * (1 + v ^ 2)) with hc
  have hA := exp_mul_one_sub_le hq hσ hσ1
  have hB := one_add_mul_sqrt_le hσ1
  have hP := one_add_mul_le hq hv1.le (by linarith : (0 : ℝ) ≤ 1 - σ) (by linarith)
  rw [← hs2] at hA hB hP
  have hP0 : 0 ≤ 1 - v ^ 2 * s ^ 2 / (2 * (1 + v ^ 2)) := by
    have : v ^ 2 * s ^ 2 / (2 * (1 + v ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hk : exp (-v ^ 2 / 2) * (1 + c * s ^ 2) * √(1 + σ) ≤ √2 * exp (-v ^ 2 / (1 + σ)) := by
    have k1 : exp (-v ^ 2 / 2) * (1 + c * s ^ 2) ≤
        exp (-v ^ 2 / (1 + σ)) * (1 + s ^ 2 / 4) := by
      calc exp (-v ^ 2 / 2) * (1 + c * s ^ 2)
          ≤ exp (-v ^ 2 / 2) * ((1 - v ^ 2 * s ^ 2 / (2 * (1 + v ^ 2))) * (1 + s ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left hP (exp_pos _).le
        _ = exp (-v ^ 2 / 2) * (1 - v ^ 2 * s ^ 2 / (2 * (1 + v ^ 2))) * (1 + s ^ 2 / 4) := by
            ring
        _ ≤ exp (-v ^ 2 / (1 + σ)) * (1 + s ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hA (by positivity)
    calc exp (-v ^ 2 / 2) * (1 + c * s ^ 2) * √(1 + σ)
        ≤ exp (-v ^ 2 / (1 + σ)) * (1 + s ^ 2 / 4) * √(1 + σ) :=
          mul_le_mul_of_nonneg_right k1 hr.le
      _ = exp (-v ^ 2 / (1 + σ)) * ((1 + s ^ 2 / 4) * √(1 + σ)) := by ring
      _ ≤ exp (-v ^ 2 / (1 + σ)) * √2 := mul_le_mul_of_nonneg_left hB (exp_pos _).le
      _ = √2 * exp (-v ^ 2 / (1 + σ)) := by ring
  unfold bivariateNormalDensity
  rw [sqrt_one_sub_sq_eq hσ1.le, ← hsdef]
  have e : exp (-v ^ 2 / 2) / (2 * π * √2) * (s⁻¹ + c * s) =
      exp (-v ^ 2 / 2) * (1 + c * s ^ 2) / (2 * π * √2 * s) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hπ : 0 < 2 * π * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk hπ.le]

theorem hasDerivAt_sqrt_one_sub {σ : ℝ} (hσ : σ < 1) :
    HasDerivAt (fun x ↦ √(1 - x)) (-1 / (2 * √(1 - σ))) σ :=
  ((hasDerivAt_id σ).const_sub 1).sqrt (by simp only [id]; linarith)

theorem hasDerivAt_sqrt_one_sub_add_pow_three {c σ : ℝ} (hσ : σ < 1) :
    HasDerivAt (fun x ↦ -2 * √(1 - x) - 2 * c / 3 * √(1 - x) ^ 3)
      ((√(1 - σ))⁻¹ + c * √(1 - σ)) σ := by
  have hs : 0 < √(1 - σ) := Real.sqrt_pos.2 (by linarith)
  have h := hasDerivAt_sqrt_one_sub hσ
  have h' := ((h.const_mul (-2)).sub ((h.pow 3).const_mul (2 * c / 3)))
  convert h' using 1
  field_simp
  ring

theorem hasDerivAt_neg_two_mul_sqrt_one_sub {σ : ℝ} (hσ : σ < 1) :
    HasDerivAt (fun x ↦ -2 * √(1 - x)) (√(1 - σ))⁻¹ σ := by
  have hs : 0 < √(1 - σ) := Real.sqrt_pos.2 (by linarith)
  have h := (hasDerivAt_sqrt_one_sub hσ).const_mul (-2)
  convert h using 1
  field_simp

theorem intervalIntegrable_inv_sqrt_one_sub_add {a b c : ℝ} (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun x ↦ (√(1 - x))⁻¹ + c * √(1 - x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.add (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_) (by fun_prop)
  exact (Real.sqrt_pos.2 (by linarith [hx.2])).ne'

theorem intervalIntegrable_density {a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun r ↦ bivariateNormalDensity r v) volume a b := by
  refine ((continuousOn_bivariateNormalDensity v).mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem one_sub_normalCdf_sub_noiseStability_ge {v ρ : ℝ} (hρ : v ^ 2 ≤ ρ) (hρ1 : ρ < 1) :
    exp (-v ^ 2 / 2) / (2 * π * √2) *
        (2 * √(1 - ρ) + 2 * ((1 - v ^ 2) / (8 * (1 + v ^ 2))) / 3 * √(1 - ρ) ^ 3) ≤
      (1 - normalCdf v) - noiseStability ρ (halfSpace e₀ v) := by
  have hq := sq_nonneg v
  have hv2 : v ^ 2 < 1 := by nlinarith
  set c := (1 - v ^ 2) / (8 * (1 + v ^ 2)) with hc
  set K := exp (-v ^ 2 / 2) / (2 * π * √2) with hK
  set F : ℝ → ℝ := fun x ↦ -2 * √(1 - x) - 2 * c / 3 * √(1 - x) ^ 3 with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF1 : F 1 = 0 := by simp [hF]
  have hlim : Tendsto (fun ρ' ↦ K * (F ρ' - F ρ)) (𝓝[<] 1) (𝓝 (K * (0 - F ρ))) := by
    rw [← hF1]
    exact ((hFc.tendsto 1).mono_left nhdsWithin_le_nhds |>.sub_const _).const_mul K
  have hle := le_of_tendsto_of_tendsto hlim
    (tendsto_integral_bivariateNormalDensity v (hq.trans hρ) hρ1) ?_
  · have e : K * (0 - F ρ) = K * (2 * √(1 - ρ) + 2 * c / 3 * √(1 - ρ) ^ 3) := by
      simp only [hF]
      ring
    rw [e] at hle
    exact hle
  filter_upwards [Ioo_mem_nhdsLT hρ1] with ρ' hρ'
  have hd : ∀ x ∈ uIcc ρ ρ', HasDerivAt F ((√(1 - x))⁻¹ + c * √(1 - x)) x := by
    intro x hx
    rw [uIcc_of_le hρ'.1.le] at hx
    exact hasDerivAt_sqrt_one_sub_add_pow_three (by linarith [hx.2, hρ'.2])
  have hint := intervalIntegrable_inv_sqrt_one_sub_add (c := c) hρ'.1.le hρ'.2
  have e2 : ∫ x in ρ..ρ', K * ((√(1 - x))⁻¹ + c * √(1 - x)) = K * (F ρ' - F ρ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  rw [← e2]
  refine intervalIntegral.integral_mono_on hρ'.1.le (hint.const_mul K)
    (intervalIntegrable_density (hq.trans hρ) hρ'.1.le hρ'.2) fun x hx ↦ ?_
  exact bivariateNormalDensity_ge hv2 (hρ.trans hx.1) (by linarith [hx.2, hρ'.2])

theorem one_sub_normalCdf_sub_noiseStability_le (v : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (1 - normalCdf v) - noiseStability ρ (halfSpace e₀ v) ≤
      exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * (2 * √(1 - ρ)) := by
  set K := exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) with hK
  set F : ℝ → ℝ := fun x ↦ -2 * √(1 - x) with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF1 : F 1 = 0 := by simp [hF]
  have hlim : Tendsto (fun ρ' ↦ K * (F ρ' - F ρ)) (𝓝[<] 1) (𝓝 (K * (0 - F ρ))) := by
    rw [← hF1]
    exact ((hFc.tendsto 1).mono_left nhdsWithin_le_nhds |>.sub_const _).const_mul K
  have hle := le_of_tendsto_of_tendsto (tendsto_integral_bivariateNormalDensity v hρ0 hρ1) hlim ?_
  · have e : K * (0 - F ρ) = K * (2 * √(1 - ρ)) := by
      simp only [hF]
      ring
    rw [e] at hle
    exact hle
  filter_upwards [Ioo_mem_nhdsLT hρ1] with ρ' hρ'
  have hd : ∀ x ∈ uIcc ρ ρ', HasDerivAt F (√(1 - x))⁻¹ x := by
    intro x hx
    rw [uIcc_of_le hρ'.1.le] at hx
    exact hasDerivAt_neg_two_mul_sqrt_one_sub (by linarith [hx.2, hρ'.2])
  have hint : IntervalIntegrable (fun x ↦ (√(1 - x))⁻¹) volume ρ ρ' := by
    have h := intervalIntegrable_inv_sqrt_one_sub_add (c := 0) hρ'.1.le hρ'.2
    simpa using h
  have e2 : ∫ x in ρ..ρ', K * (√(1 - x))⁻¹ = K * (F ρ' - F ρ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  rw [← e2]
  refine intervalIntegral.integral_mono_on hρ'.1.le
    (intervalIntegrable_density hρ0 hρ'.1.le hρ'.2) (hint.const_mul K) fun x hx ↦ ?_
  exact bivariateNormalDensity_le hρ0 hx.1 (by linarith [hx.2, hρ'.2])

end B0130
