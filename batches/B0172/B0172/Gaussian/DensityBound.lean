module

public import B0172.Gaussian.Density
public import B0172.Gaussian.Subspace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem lintegral_ite_mul_max_pow {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (c w h : ℝ) (m : ℕ) :
    ∫⁻ s, ENNReal.ofReal (if c + β * s ≤ h then κ * max (w + (c + β * s)) 0 ^ (m + 1) else 0) =
      ENNReal.ofReal (κ * max (w + h) 0 ^ (m + 2) / ((m + 2) * β)) := by
  set lo := (-w - c) / β
  set hi := (h - c) / β
  have hlo : ∀ s, lo ≤ s ↔ 0 ≤ w + (c + β * s) := fun s ↦ by
    rw [div_le_iff₀ hβ]
    constructor <;> intro h' <;> linarith
  have hhi : ∀ s, s ≤ hi ↔ c + β * s ≤ h := fun s ↦ by
    rw [le_div_iff₀ hβ]
    constructor <;> intro h' <;> linarith
  have hfun : (fun s ↦ ENNReal.ofReal
      (if c + β * s ≤ h then κ * max (w + (c + β * s)) 0 ^ (m + 1) else 0)) =
      (Icc lo hi).indicator fun s ↦ ENNReal.ofReal (κ * (w + (c + β * s)) ^ (m + 1)) := by
    funext s
    by_cases hs : s ∈ Icc lo hi
    · rw [indicator_of_mem hs, ite_eq_left ((hhi s).1 hs.2), max_eq_left ((hlo s).1 hs.1)]
    · rw [indicator_of_notMem hs]
      split_ifs with h1
      · have h2 : w + (c + β * s) < 0 := by
          by_contra h3
          exact hs ⟨(hlo s).2 (not_lt.1 h3), (hhi s).2 h1⟩
        rw [max_eq_right h2.le]
        simp
      · simp
  rw [hfun, lintegral_indicator measurableSet_Icc]
  rcases le_or_gt lo hi with hle | hlt
  · have hwh : 0 ≤ w + h := by
      have := (hlo hi).1 hle
      have h4 : c + β * hi = h := by
        simp only [hi]
        field_simp
        ring
      rw [h4] at this
      exact this
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)))
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs ↦
        mul_nonneg hκ (pow_nonneg ((hlo s).1 hs.1) _))),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ s ∈ uIcc lo hi, HasDerivAt
        (fun s ↦ κ * (w + (c + β * s)) ^ (m + 2) / ((m + 2) * β))
        (κ * (w + (c + β * s)) ^ (m + 1)) s := by
      intro s _
      have h1 : HasDerivAt (fun s ↦ w + (c + β * s)) β s := by
        simpa using ((hasDerivAt_id s).const_mul β).const_add c |>.const_add w
      have h2 := ((h1.pow (m + 2)).const_mul κ).div_const ((m + 2) * β)
      convert h2 using 1
      have hβ' : β ≠ 0 := hβ.ne'
      have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    congr 1
    have h5 : w + (c + β * hi) = w + h := by
      simp only [hi]
      field_simp
      ring
    have h6 : w + (c + β * lo) = 0 := by
      simp only [lo]
      field_simp
      ring
    simp only [h5, h6, max_eq_left hwh]
    simp
  · rw [Icc_eq_empty_of_lt hlt, Measure.restrict_empty, lintegral_zero_measure]
    have hwh : w + h < 0 := by
      by_contra h3
      push Not at h3
      apply absurd hlt
      push Not
      rw [div_le_div_iff_of_pos_right hβ]
      linarith
    rw [max_eq_right hwh.le]
    simp

theorem lintegral_max_pow_three_mul_exp :
    ∫⁻ t, ENNReal.ofReal (max t 0 ^ 3 * exp (-t ^ 2 / 2)) = ENNReal.ofReal 2 := by
  have hfun : (fun t ↦ ENNReal.ofReal (max t 0 ^ 3 * exp (-t ^ 2 / 2))) =
      (Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ 3 * exp (-t ^ 2 / 2)) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, max_eq_left (le_of_lt ht)]
    · rw [indicator_of_notMem ht, max_eq_right (not_lt.1 ht)]
      simp
  rw [hfun, lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_pow_mul_exp 3).integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦
      mul_nonneg (pow_nonneg (le_of_lt ht) _) (exp_pos _).le))]
  congr 1
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -((t ^ 2 + 2) * exp (-t ^ 2 / 2)))
      (t ^ 3 * exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t ↦ exp (-t ^ 2 / 2)) (exp (-t ^ 2 / 2) * (-(2 * t) / 2)) t := by
      have h0 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-(2 * t) / 2) t := by
        have := ((hasDerivAt_pow 2 t).neg).div_const 2
        convert this using 1
        norm_num
      exact h0.exp
    have h2 : HasDerivAt (fun t ↦ t ^ 2 + 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const 2
    convert (h2.mul h1).neg using 1
    ring
  have hlim : Tendsto (fun t ↦ -((t ^ 2 + 2) * exp (-t ^ 2 / 2))) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hu
    have h2 := ((h1.const_mul 2).add (h0.const_mul 2)).neg
    simp only [mul_zero, add_zero, neg_zero] at h2
    refine h2.congr fun t ↦ ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
    rw [show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrable_pow_mul_exp 3).integrableOn hlim]
  simp

theorem lintegral_euclideanSpace_three_le (F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) :
    ∫⁻ x, F x ≤ ∫⁻ s₀, ∫⁻ s₁, ∫⁻ s₂, F (WithLp.toLp 2 ![s₀, s₁, s₂]) := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) F]
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  rw [← h2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (lintegral_mono fun s₀ ↦ ?_)
  have h3 := (volume_preserving_finTwoArrow ℝ).symm
  rw [← h3.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (le_of_eq ?_)
  congr 1
  funext s₁
  congr 1
  funext s₂
  congr 2
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

theorem gaussianDensity_three_le (s : EuclideanSpace ℝ (Fin 3)) :
    gaussianDensity 3 s ≤ ((√(2 * π)) ^ 3)⁻¹ * exp (-s 0 ^ 2 / 2) := by
  unfold gaussianDensity
  have h : s 0 ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
  gcongr _ * exp ?_
  linarith

theorem map_stdGaussian_orthonormal_three {e f g : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hef : ⟪e, f⟫ = 0) (heg : ⟪e, g⟫ = 0) (hfg : ⟪f, g⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, f, g] i))) =
      stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
  refine map_stdGaussian_of_inner_eq _ (fun t ↦ t 0 • e + t 1 • f + t 2 • g) (fun x t ↦ ?_)
    (fun t ↦ ?_)
  · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    simp only [PiLp.inner_apply (ι := Fin 3), Fin.sum_univ_three]
    simp [real_inner_comm]
  · have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
    have hgg : ⟪g, g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hg]; norm_num
    have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
    have hge : ⟪g, e⟫ = 0 := by rw [real_inner_comm]; exact heg
    have hgf : ⟪g, f⟫ = 0 := by rw [real_inner_comm]; exact hfg
    have h : ‖t 0 • e + t 1 • f + t 2 • g‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hee, hff, hgg, hef, heg, hfg, hfe, hge, hgf]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end B0172
