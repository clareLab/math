module

public import B0129.NormalBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0129

open MeasureTheory Real Set Filter Topology
open B0070

noncomputable def bivariateNormalPDF (ρ p q : ℝ) : ℝ :=
  exp (-(p ^ 2 - 2 * ρ * p * q + q ^ 2) / (2 * (1 - ρ ^ 2))) / (2 * π * √(1 - ρ ^ 2))

noncomputable def orthantProbability (ρ p q : ℝ) : ℝ :=
  ∫ x in Ici p, normalCdf ((ρ * x - q) / √(1 - ρ ^ 2)) * phi x

theorem one_sub_sq_pos_of_mem {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [hρ.1, hρ.2]

theorem phi_mul_phi_div_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x q : ℝ) :
    phi x * phi ((ρ * x - q) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) = bivariateNormalPDF ρ x q := by
  have h1 := one_sub_sq_pos_of_mem hρ
  have hs := Real.sqrt_pos.2 h1
  have hs2 := Real.sq_sqrt h1.le
  have hpi2 : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have e : -x ^ 2 / 2 + -((ρ * x - q) / √(1 - ρ ^ 2)) ^ 2 / 2 =
      -(x ^ 2 - 2 * ρ * x * q + q ^ 2) / (2 * (1 - ρ ^ 2)) := by
    rw [div_pow, hs2]
    field_simp
    ring
  unfold phi bivariateNormalPDF
  rw [← e, exp_add]
  calc (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) *
        ((√(2 * π))⁻¹ * exp (-((ρ * x - q) / √(1 - ρ ^ 2)) ^ 2 / 2)) / √(1 - ρ ^ 2) =
      ((√(2 * π))⁻¹) ^ 2 * (exp (-x ^ 2 / 2) *
        exp (-((ρ * x - q) / √(1 - ρ ^ 2)) ^ 2 / 2)) / √(1 - ρ ^ 2) := by ring
    _ = (2 * π)⁻¹ * (exp (-x ^ 2 / 2) *
        exp (-((ρ * x - q) / √(1 - ρ ^ 2)) ^ 2 / 2)) / √(1 - ρ ^ 2) := by rw [inv_pow, hpi2]
    _ = _ := by ring

theorem bivariateNormalPDF_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    0 < bivariateNormalPDF ρ p q := by
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos_of_mem hρ)
  unfold bivariateNormalPDF
  positivity

theorem bivariateNormalPDF_le {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    bivariateNormalPDF ρ p q ≤ 1 / (2 * π * √(1 - ρ ^ 2)) := by
  have hs := Real.sqrt_pos.2 (one_sub_sq_pos_of_mem hρ)
  have h1 := one_sub_sq_pos_of_mem hρ
  unfold bivariateNormalPDF
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [exp_le_one_iff]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have : 0 ≤ p ^ 2 - 2 * ρ * p * q + q ^ 2 := by
    nlinarith [sq_nonneg (p - ρ * q), sq_nonneg q, mul_nonneg h1.le (sq_nonneg q)]
  linarith

theorem hasDerivAt_sqrt_one_sub_sq {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun r ↦ √(1 - r ^ 2)) (-ρ / √(1 - ρ ^ 2)) ρ := by
  have h1 := one_sub_sq_pos_of_mem hρ
  refine ((hasDerivAt_const_sub_sq 1 ρ).sqrt h1.ne').congr_deriv ?_
  have hs := Real.sqrt_pos.2 h1
  field_simp

theorem hasDerivAt_affine_div_sqrt {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x q : ℝ) :
    HasDerivAt (fun r ↦ (r * x - q) / √(1 - r ^ 2))
      ((x - ρ * q) / √(1 - ρ ^ 2) ^ 3) ρ := by
  have h1 := one_sub_sq_pos_of_mem hρ
  have hs := Real.sqrt_pos.2 h1
  have hs2 := Real.sq_sqrt h1.le
  have hc : HasDerivAt (fun r ↦ r * x - q) (1 * x) ρ := ((hasDerivAt_id ρ).mul_const x).sub_const q
  refine (hc.div (hasDerivAt_sqrt_one_sub_sq hρ) hs.ne').congr_deriv ?_
  set s := √(1 - ρ ^ 2)
  have e : 1 * x * s - (ρ * x - q) * (-ρ / s) = (x * s ^ 2 + ρ * (ρ * x - q)) / s := by
    field_simp
    ring
  rw [e, hs2]
  field_simp
  linear_combination (x - ρ * q) * hs2

theorem normalCdf_mul_phi_le (ρ x q : ℝ) :
    |normalCdf ((ρ * x - q) / √(1 - ρ ^ 2)) * phi x| ≤ phi x := by
  rw [abs_mul, abs_of_nonneg (normalCdf_nonneg _), abs_of_pos (phi_pos x)]
  exact mul_le_of_le_one_left (phi_pos x).le (normalCdf_le_one _)

theorem integrable_abs_add_mul_phi (q : ℝ) :
    Integrable (fun x : ℝ ↦ (|x| + |q|) * phi x) := by
  have h1 : Integrable (fun x : ℝ ↦ x * phi x) := by simpa using integrable_pow_mul_phi 1
  have h2 : Integrable (fun x : ℝ ↦ |x * phi x|) := h1.abs
  have h3 : (fun x : ℝ ↦ (|x| + |q|) * phi x) = fun x ↦ |x * phi x| + |q| * phi x := by
    funext x
    rw [abs_mul, abs_of_pos (phi_pos x)]
    ring
  rw [h3]
  exact h2.add (integrable_phi.const_mul _)

theorem integral_bivariateNormalPDF_mul {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    ∫ x in Ici p, bivariateNormalPDF ρ x q * ((x - ρ * q) / (1 - ρ ^ 2)) =
      bivariateNormalPDF ρ p q := by
  have h1 := one_sub_sq_pos_of_mem hρ
  have hs := Real.sqrt_pos.2 h1
  have hd : ∀ x ∈ Ici p, HasDerivAt (fun x ↦ -bivariateNormalPDF ρ x q)
      (bivariateNormalPDF ρ x q * ((x - ρ * q) / (1 - ρ ^ 2))) x := by
    intro x _
    have hE : HasDerivAt (fun x ↦ -(x ^ 2 - 2 * ρ * x * q + q ^ 2) / (2 * (1 - ρ ^ 2)))
        (-(2 * x - 2 * ρ * q) / (2 * (1 - ρ ^ 2))) x := by
      have hl := ((hasDerivAt_id x).const_mul (2 * ρ)).mul_const q
      have := ((((hasDerivAt_pow 2 x).sub hl).add_const (q ^ 2)).neg).div_const
        (2 * (1 - ρ ^ 2))
      refine this.congr_deriv ?_
      simp
    refine ((hE.exp.div_const (2 * π * √(1 - ρ ^ 2))).neg).congr_deriv ?_
    unfold bivariateNormalPDF
    field_simp
  have hint : IntegrableOn (fun x ↦ bivariateNormalPDF ρ x q * ((x - ρ * q) / (1 - ρ ^ 2)))
      (Ioi p) := by
    refine Integrable.integrableOn ?_
    have hb : Integrable (fun x : ℝ ↦ (|x| + |q|) * phi x * (phi 0 / √(1 - ρ ^ 2) / (1 - ρ ^ 2))) :=
      (integrable_abs_add_mul_phi q).mul_const _
    refine hb.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine (Continuous.mul ?_ ?_).aestronglyMeasurable
      · unfold bivariateNormalPDF
        fun_prop
      · fun_prop
    · rw [← phi_mul_phi_div_eq hρ, Real.norm_eq_abs, abs_mul, abs_div, abs_div,
        abs_of_pos h1, abs_of_pos hs, abs_mul, abs_of_pos (phi_pos _), abs_of_pos (phi_pos _)]
      have k1 : |x - ρ * q| ≤ |x| + |q| := by
        have := abs_sub (x) (ρ * q)
        have : |ρ * q| ≤ |q| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨hρ.1.le, hρ.2.le⟩)
        linarith
      have k2 := phi_le ((ρ * x - q) / √(1 - ρ ^ 2))
      have k3 := phi_pos x
      have k5 := phi_pos 0
      calc phi x * phi ((ρ * x - q) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) * (|x - ρ * q| / (1 - ρ ^ 2))
          ≤ phi x * phi 0 / √(1 - ρ ^ 2) * ((|x| + |q|) / (1 - ρ ^ 2)) := by
            gcongr
        _ = (|x| + |q|) * phi x * (phi 0 / √(1 - ρ ^ 2) / (1 - ρ ^ 2)) := by ring
  have hlim : Tendsto (fun x ↦ -bivariateNormalPDF ρ x q) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x ↦ phi x * (phi 0 / √(1 - ρ ^ 2))) atTop (𝓝 0) := by
      simpa using tendsto_phi_atTop.mul_const (phi 0 / √(1 - ρ ^ 2))
    have h2 : Tendsto (fun x ↦ bivariateNormalPDF ρ x q) atTop (𝓝 0) := by
      refine squeeze_zero (fun x ↦ (bivariateNormalPDF_pos hρ x q).le) (fun x ↦ ?_) h0
      rw [← phi_mul_phi_div_eq hρ]
      have := phi_le ((ρ * x - q) / √(1 - ρ ^ 2))
      have := phi_pos x
      have := phi_pos 0
      calc phi x * phi ((ρ * x - q) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) ≤
          phi x * phi 0 / √(1 - ρ ^ 2) := by gcongr
        _ = phi x * (phi 0 / √(1 - ρ ^ 2)) := by ring
    simpa using h2.neg
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim]
  ring

theorem hasDerivAt_orthantProbability {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    HasDerivAt (fun ρ ↦ orthantProbability ρ p q) (bivariateNormalPDF ρ₀ p q) ρ₀ := by
  have habs : |ρ₀| < 1 := abs_lt.2 ⟨hρ.1, hρ.2⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - |ρ₀|) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; linarith [abs_nonneg ρ₀]
  have hmem : ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ), ρ ∈ Ioo (-1 : ℝ) 1 ∧ δ ≤ 1 - ρ ^ 2 := by
    intro ρ hρ'
    have h1 : |ρ| ≤ 1 - δ := by
      rw [abs_le]
      constructor <;> cases abs_cases ρ₀ <;> linarith [hρ'.1, hρ'.2]
    refine ⟨⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, ?_⟩
    have : ρ ^ 2 ≤ (1 - δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hm : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hnhds : Ioo (ρ₀ - δ) (ρ₀ + δ) ∈ 𝓝 ρ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont : ∀ ρ, Continuous fun x : ℝ ↦ normalCdf ((ρ * x - q) / √(1 - ρ ^ 2)) * phi x :=
    fun ρ ↦ (continuous_normalCdf.comp (by fun_prop)).mul continuous_phi
  have hbound : Integrable (fun x : ℝ ↦ (|x| + |q|) * phi x / √δ ^ 3)
      (volume.restrict (Ici p)) := ((integrable_abs_add_mul_phi q).div_const _).integrableOn
  have hbd : ∀ᵐ x ∂(volume.restrict (Ici p)), ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ),
      ‖phi ((ρ * x - q) / √(1 - ρ ^ 2)) * ((x - ρ * q) / √(1 - ρ ^ 2) ^ 3) * phi x‖ ≤
        (|x| + |q|) * phi x / √δ ^ 3 := by
    refine ae_of_all _ fun x ρ hρ' ↦ ?_
    obtain ⟨hρI, hδρ⟩ := hmem ρ hρ'
    have h1 := one_sub_sq_pos_of_mem hρI
    have hs := Real.sqrt_pos.2 h1
    have hsm : √δ ≤ √(1 - ρ ^ 2) := Real.sqrt_le_sqrt hδρ
    have e1 := phi_le_one ((ρ * x - q) / √(1 - ρ ^ 2))
    have e0 := phi_pos ((ρ * x - q) / √(1 - ρ ^ 2))
    have e4 := phi_pos x
    have e2 : |x - ρ * q| ≤ |x| + |q| := by
      have := abs_sub x (ρ * q)
      have : |ρ * q| ≤ |q| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨hρI.1.le, hρI.2.le⟩)
      linarith
    have e3 : 1 / √(1 - ρ ^ 2) ^ 3 ≤ 1 / √δ ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hm 3) (pow_le_pow_left₀ hm.le hsm 3)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos e0, abs_of_pos e4,
      abs_of_pos (pow_pos hs 3)]
    calc phi ((ρ * x - q) / √(1 - ρ ^ 2)) * (|x - ρ * q| / √(1 - ρ ^ 2) ^ 3) * phi x =
        phi ((ρ * x - q) / √(1 - ρ ^ 2)) * (|x - ρ * q| * (1 / √(1 - ρ ^ 2) ^ 3)) * phi x := by
          ring
      _ ≤ 1 * ((|x| + |q|) * (1 / √δ ^ 3)) * phi x := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul e1 (mul_le_mul e2 e3 (by positivity)
            (by positivity)) (by positivity) zero_le_one) e4.le
      _ = (|x| + |q|) * phi x / √δ ^ 3 := by ring
  have hdiff : ∀ᵐ x ∂(volume.restrict (Ici p)), ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ),
      HasDerivAt (fun ρ ↦ normalCdf ((ρ * x - q) / √(1 - ρ ^ 2)) * phi x)
        (phi ((ρ * x - q) / √(1 - ρ ^ 2)) * ((x - ρ * q) / √(1 - ρ ^ 2) ^ 3) * phi x) ρ := by
    refine ae_of_all _ fun x ρ hρ' ↦ ?_
    obtain ⟨hρI, -⟩ := hmem ρ hρ'
    exact ((hasDerivAt_normalCdf _).comp ρ (hasDerivAt_affine_div_sqrt hρI x q)).mul_const
      (phi x)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall fun ρ ↦ (hcont ρ).aestronglyMeasurable)
    ((integrable_phi.mono' (hcont ρ₀).aestronglyMeasurable
      (ae_of_all _ fun x ↦ normalCdf_mul_phi_le ρ₀ x q)).integrableOn)
    ((Continuous.mul (Continuous.mul (continuous_phi.comp (by fun_prop)) (by fun_prop))
      continuous_phi).aestronglyMeasurable) hbd hbound hdiff
  have h1 := one_sub_sq_pos_of_mem hρ
  have hs := Real.sqrt_pos.2 h1
  have hs2 := Real.sq_sqrt h1.le
  have hs3 : √(1 - ρ₀ ^ 2) ^ 3 = √(1 - ρ₀ ^ 2) * (1 - ρ₀ ^ 2) := by
    rw [pow_succ, hs2]
    ring
  have heq : ∫ x in Ici p, phi ((ρ₀ * x - q) / √(1 - ρ₀ ^ 2)) *
      ((x - ρ₀ * q) / √(1 - ρ₀ ^ 2) ^ 3) * phi x = bivariateNormalPDF ρ₀ p q := by
    rw [← integral_bivariateNormalPDF_mul hρ p q]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    rw [← phi_mul_phi_div_eq hρ, hs3, ← div_div]
    ring
  rw [← heq]
  exact h

theorem tendsto_sqrt_one_sub_sq_nhdsLT :
    Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) (𝓝 1) (𝓝 (√(1 - 1 ^ 2))) :=
      ((continuous_const.sub (continuous_pow 2)).sqrt).tendsto 1
    rw [show √(1 - (1 : ℝ) ^ 2) = 0 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    exact Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])

theorem tendsto_affine_div_sqrt_atTop {x q : ℝ} (h : q < x) :
    Tendsto (fun ρ : ℝ ↦ (ρ * x - q) / √(1 - ρ ^ 2)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun ρ : ℝ ↦ ρ * x - q) (𝓝[<] 1) (𝓝 (1 * x - q)) :=
    (((continuous_id.mul continuous_const).sub continuous_const).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h2 := tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_one_sub_sq_nhdsLT
  have := Filter.Tendsto.pos_mul_atTop (by linarith : (0 : ℝ) < 1 * x - q) h1 h2
  simpa [div_eq_mul_inv] using this

theorem tendsto_affine_div_sqrt_atBot {x q : ℝ} (h : x < q) :
    Tendsto (fun ρ : ℝ ↦ (ρ * x - q) / √(1 - ρ ^ 2)) (𝓝[<] 1) atBot := by
  have h1 : Tendsto (fun ρ : ℝ ↦ q - ρ * x) (𝓝[<] 1) (𝓝 (q - 1 * x)) :=
    ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h2 := tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_one_sub_sq_nhdsLT
  have := tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.pos_mul_atTop (by linarith : (0 : ℝ) < q - 1 * x) h1 h2)
  refine this.congr fun ρ ↦ ?_
  simp only [Function.comp, div_eq_mul_inv]
  ring

theorem tendsto_orthantProbability (p q : ℝ) :
    Tendsto (fun ρ ↦ orthantProbability ρ p q) (𝓝[<] 1) (𝓝 (1 - normalCdf (max p q))) := by
  have hlim : Tendsto (fun ρ ↦ orthantProbability ρ p q) (𝓝[<] 1)
      (𝓝 (∫ x in Ici p, (Ioi q).indicator phi x)) := by
    refine tendsto_integral_filter_of_dominated_convergence phi
      (Eventually.of_forall fun ρ ↦ ((continuous_normalCdf.comp (by fun_prop)).mul
        continuous_phi).aestronglyMeasurable)
      (Eventually.of_forall fun ρ ↦ ae_of_all _ fun x ↦ ?_) integrable_phi.integrableOn ?_
    · rw [Real.norm_eq_abs]
      exact normalCdf_mul_phi_le ρ x q
    · have hq : ∀ᵐ x ∂(volume.restrict (Ici p)), x ≠ q := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        simp
      filter_upwards [hq] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · rw [indicator_of_notMem (show x ∉ Ioi q from not_lt.2 h.le)]
        have := (tendsto_normalCdf_atBot.comp (tendsto_affine_div_sqrt_atBot h)).mul_const
          (phi x)
        simpa using this
      · rw [indicator_of_mem (show x ∈ Ioi q from h)]
        have := (tendsto_normalCdf_atTop.comp (tendsto_affine_div_sqrt_atTop h)).mul_const
          (phi x)
        simpa using this
  convert hlim using 2
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rcases le_or_gt p q with h | h
  · rw [max_eq_right h, show Ioi q ∩ Ici p = Ioi q by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun hx ↦ hx.1
      · exact fun hx ↦ ⟨hx, by linarith⟩, integral_Ioi_phi]
  · rw [max_eq_left h.le, show Ioi q ∩ Ici p = Ici p by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun hx ↦ hx.2
      · exact fun hx ↦ ⟨by linarith, hx⟩, integral_Ici_phi]

end B0129
