module

public import B0142.Model.Posterior
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)} {W : Ω → ℝ} {C : ℝ}

theorem continuous_likelihood (hX : Measurable X) (hW : Measurable W) (hC : ∀ ω, |W ω| ≤ C) :
    Continuous (likelihood P X W) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  refine continuousAt_of_dominated (bound := fun _ ↦ C * exp ((‖y₀‖ + 1) ^ 2 / 2))
    (Eventually.of_forall fun y ↦ (hW.mul (measurable_likelihoodRatio.comp
      (hX.prodMk measurable_const))).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun ω ↦ (continuous_const.mul (continuous_likelihoodRatio.comp
      (continuous_const.prodMk continuous_id))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihoodRatio_pos _ _)]
  have hy' : ‖y‖ ≤ ‖y₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y y₀
    linarith
  refine mul_le_mul (hC ω) ((likelihoodRatio_le _ _).trans (exp_le_exp.2 ?_))
    (likelihoodRatio_pos _ _).le ((abs_nonneg _).trans (hC ω))
  have : ‖y‖ ^ 2 ≤ (‖y₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
  linarith

omit [IsProbabilityMeasure P] in
theorem likelihood_nonneg (hW0 : ∀ ω, 0 ≤ W ω) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ likelihood P X W y :=
  integral_nonneg fun ω ↦ mul_nonneg (hW0 ω) (likelihoodRatio_pos _ _).le

theorem likelihood_pos (hX : Measurable X) (hW : Measurable W) (hC : ∀ ω, |W ω| ≤ C)
    (hW0 : ∀ ω, 0 ≤ W ω) (hpos : 0 < ∫ ω, W ω ∂P) (y : EuclideanSpace ℝ (Fin d)) :
    0 < likelihood P X W y := by
  have hWi : Integrable W P :=
    Integrable.of_bound hW.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  unfold likelihood
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ mul_nonneg (hW0 ω) (likelihoodRatio_pos _ _).le)
    (integrable_mul_likelihoodRatio hW.aestronglyMeasurable hC hX y)]
  rw [integral_pos_iff_support_of_nonneg hW0 hWi] at hpos
  have : Function.support (fun ω ↦ W ω * likelihoodRatio (X ω) y) = Function.support W := by
    ext ω
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (likelihoodRatio_pos _ _).ne'⟩⟩
  rwa [this]

theorem likelihood_convex_comb_le (hX : Measurable X) (hW : Measurable W)
    (hC : ∀ ω, |W ω| ≤ C) (hW0 : ∀ ω, 0 ≤ W ω) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (y y' : EuclideanSpace ℝ (Fin d)) :
    likelihood P X W (a • y + b • y') ≤ likelihood P X W y ^ a * likelihood P X W y' ^ b := by
  have hu : ∀ z ω, 0 ≤ W ω * likelihoodRatio (X ω) z := fun z ω ↦
    mul_nonneg (hW0 ω) (likelihoodRatio_pos _ _).le
  have hL : ∀ z, ENNReal.ofReal (likelihood P X W z) =
      ∫⁻ ω, ENNReal.ofReal (W ω * likelihoodRatio (X ω) z) ∂P := fun z ↦
    ofReal_integral_eq_lintegral_ofReal
      (integrable_mul_likelihoodRatio hW.aestronglyMeasurable hC hX z) (ae_of_all _ (hu z))
  have hpt : ∀ ω, W ω * likelihoodRatio (X ω) (a • y + b • y') =
      (W ω * likelihoodRatio (X ω) y) ^ a * (W ω * likelihoodRatio (X ω) y') ^ b := by
    intro ω
    have hk : likelihoodRatio (X ω) (a • y + b • y') =
        likelihoodRatio (X ω) y ^ a * likelihoodRatio (X ω) y' ^ b := by
      unfold likelihoodRatio
      rw [← exp_mul, ← exp_mul, ← exp_add]
      congr 1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination (‖X ω‖ ^ 2 / 2) * hab
    rw [hk, mul_rpow (hW0 ω) (likelihoodRatio_pos _ _).le,
      mul_rpow (hW0 ω) (likelihoodRatio_pos _ _).le]
    have hWab : W ω = W ω ^ a * W ω ^ b := by
      rw [← rpow_add' (hW0 ω) (by linarith), hab, rpow_one]
    conv_lhs => rw [hWab]
    ring
  have hm : ∀ z (r : ℝ), Measurable fun ω ↦ ENNReal.ofReal ((W ω * likelihoodRatio (X ω) z) ^ r) :=
    fun z r ↦ ((hW.mul (measurable_likelihoodRatio.comp
      (hX.prodMk measurable_const))).pow_const r).ennreal_ofReal
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.holderConjugate_one_div ha hb hab)
    (hm y a).aemeasurable (hm y' b).aemeasurable
  have e1 : ∀ z (r : ℝ), 0 < r → ∀ ω,
      ENNReal.ofReal ((W ω * likelihoodRatio (X ω) z) ^ r) ^ (1 / r) =
        ENNReal.ofReal (W ω * likelihoodRatio (X ω) z) := by
    intro z r hr ω
    rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (hu z ω) r) (by positivity),
      ← rpow_mul (hu z ω), mul_one_div_cancel hr.ne', rpow_one]
  have e2 : ∫⁻ ω, ENNReal.ofReal ((W ω * likelihoodRatio (X ω) y) ^ a) *
      ENNReal.ofReal ((W ω * likelihoodRatio (X ω) y') ^ b) ∂P =
        ENNReal.ofReal (likelihood P X W (a • y + b • y')) := by
    rw [hL]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (rpow_nonneg (hu y ω) a), hpt]
  simp only [Pi.mul_apply, e1 y a ha, e1 y' b hb, ← hL, one_div_one_div] at hH
  rw [e2, ENNReal.ofReal_rpow_of_nonneg (likelihood_nonneg hW0 y) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (likelihood_nonneg hW0 y') hb.le,
    ← ENNReal.ofReal_mul (rpow_nonneg (likelihood_nonneg hW0 y) a)] at hH
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rpow_nonneg (likelihood_nonneg hW0 y) a)
    (rpow_nonneg (likelihood_nonneg hW0 y') b))).1 hH

theorem convexOn_log_likelihood (hX : Measurable X) (hW : Measurable W)
    (hC : ∀ ω, |W ω| ≤ C) (hW0 : ∀ ω, 0 ≤ W ω) (hpos : ∀ y, 0 < likelihood P X W y) :
    ConvexOn ℝ univ (fun y ↦ log (likelihood P X W y)) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  have h := likelihood_convex_comb_le (P := P) hX hW hC hW0 ha' hb' hab y y'
  calc log (likelihood P X W (a • y + b • y'))
      ≤ log (likelihood P X W y ^ a * likelihood P X W y' ^ b) := log_le_log (hpos _) h
    _ = a * log (likelihood P X W y) + b * log (likelihood P X W y') := by
      rw [log_mul (rpow_pos_of_pos (hpos y) a).ne' (rpow_pos_of_pos (hpos y') b).ne',
        log_rpow (hpos y), log_rpow (hpos y')]

theorem integrable_likelihoodRatio_prod_swap (hX : Measurable X) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ likelihoodRatio (X p.2) p.1)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ likelihoodRatio (X p.2) p.1) :=
    measurable_likelihoodRatio.comp ((hX.comp measurable_snd).prodMk measurable_fst)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (likelihoodRatio_pos _ _).le),
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_likelihoodRatio]
  simp

theorem integrable_mul_likelihoodRatio_prod (hX : Measurable X) (hW : Measurable W)
    (hC : ∀ ω, |W ω| ≤ C) :
    Integrable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      W ω * likelihoodRatio (X ω) y) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) := by
  refine ((integrable_likelihoodRatio_prod_swap hX).const_mul C).mono'
    ((hW.comp measurable_snd).mul (measurable_likelihoodRatio.comp
      ((hX.comp measurable_snd).prodMk measurable_fst))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  show |W p.2 * likelihoodRatio (X p.2) p.1| ≤ C * likelihoodRatio (X p.2) p.1
  rw [abs_mul]
  rw [abs_of_pos (likelihoodRatio_pos _ _)]
  exact mul_le_mul_of_nonneg_right (hC _) (likelihoodRatio_pos _ _).le

theorem integrable_likelihood (hX : Measurable X) (hW : Measurable W) (hC : ∀ ω, |W ω| ≤ C) :
    Integrable (likelihood P X W) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (integrable_mul_likelihoodRatio_prod hX hW hC).integral_prod_left

theorem integrable_marginalDensity (hX : Measurable X) :
    Integrable (marginalDensity P X) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (integrable_likelihoodRatio_prod_swap hX).integral_prod_left

theorem integral_likelihood (hX : Measurable X) (hW : Measurable W) (hC : ∀ ω, |W ω| ≤ C) :
    ∫ y, likelihood P X W y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ∫ ω, W ω ∂P := by
  unfold likelihood
  rw [integral_integral_swap (integrable_mul_likelihoodRatio_prod hX hW hC)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [integral_const_mul, integral_likelihoodRatio, mul_one]

theorem integral_marginalDensity (hX : Measurable X) :
    ∫ y, marginalDensity P X y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  unfold marginalDensity
  rw [integral_integral_swap (integrable_likelihoodRatio_prod_swap hX)]
  simp_rw [integral_likelihoodRatio]
  simp

end B0142
