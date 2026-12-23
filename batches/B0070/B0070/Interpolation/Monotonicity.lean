module

public import B0070.Interpolation.Bounds
public import B0070.Normal.Lipschitz
public import B0070.OrnsteinUhlenbeck.HalfSpace
public import B0070.Gaussian.Stein

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

noncomputable def semigroupInterpolation (ρ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    ℝ :=
  ∫ y, halfSpaceNoiseStability ((ρ - s ^ 2) / (1 - s ^ 2)) (ornsteinUhlenbeck s (A.indicator 1) y)
    ∂γ[n]

theorem sub_sq_div_one_sub_sq_mem_Icc {ρ s : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc 0 √ρ) :
    (ρ - s ^ 2) / (1 - s ^ 2) ∈ Icc 0 ρ := by
  have hs2 : s ^ 2 ≤ ρ := by
    have := pow_le_pow_left₀ hs.1 hs.2 2
    rwa [Real.sq_sqrt hρ.1.le] at this
  have h1 : 0 < 1 - s ^ 2 := by linarith [hρ.2]
  refine ⟨div_nonneg (by linarith) h1.le, ?_⟩
  rw [div_le_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right hρ.2.le (sq_nonneg s)]

theorem sub_sq_div_one_sub_sq_mem_Ioo {ρ s : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc 0 √ρ) : (ρ - s ^ 2) / (1 - s ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
  have h := sub_sq_div_one_sub_sq_mem_Icc hρ hs
  exact ⟨by linarith [h.1], by linarith [h.2, hρ.2]⟩

theorem sqrt_lt_one {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : √ρ < 1 := by
  rw [Real.sqrt_lt' one_pos]
  linarith [hρ.2]

theorem mem_Ioo_of_mem_Icc_sqrt {ρ s : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc 0 √ρ) :
    s ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 (sqrt_lt_one hρ)⟩

theorem hasDerivAt_sub_sq_div_one_sub_sq (ρ : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ (ρ - s ^ 2) / (1 - s ^ 2)) (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) s := by
  have h1 := one_sub_sq_pos hs
  convert (hasDerivAt_const_sub_sq ρ s).div (hasDerivAt_const_sub_sq 1 s) h1.ne' using 1
  field_simp
  ring

theorem semigroupInterpolation_zero {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (ρ : ℝ) :
    semigroupInterpolation ρ A 0 =
      halfSpaceNoiseStability ρ ((γ[n]).real A) := by
  unfold semigroupInterpolation
  simp_rw [ornsteinUhlenbeck_zero, integral_indicator_one hA]
  simp

theorem semigroupInterpolation_sqrt {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    semigroupInterpolation ρ A √ρ = noiseStability ρ A := by
  unfold semigroupInterpolation
  rw [Real.sq_sqrt hρ.1.le, sub_self, zero_div]
  have hs : √ρ ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, (sqrt_lt_one hρ).le⟩
  have h := noiseStability_eq_integral_sq hA hs
  rw [Real.sq_sqrt hρ.1.le] at h
  rw [h]
  congr 1
  ext y
  exact halfSpaceNoiseStability_zero (ornsteinUhlenbeck_indicator_mem_Icc hA _ y)

theorem measurable_ornsteinUhlenbeck_indicator {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (s : ℝ) : Measurable (ornsteinUhlenbeck s (A.indicator 1)) :=
  measurable_ornsteinUhlenbeck (measurable_one.indicator hA) s

theorem continuousOn_semigroupInterpolation {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (semigroupInterpolation ρ A) (Icc 0 √ρ) := by
  refine continuousOn_of_dominated (bound := fun _ ↦ 1) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (integrable_const 1) (ae_of_all _ fun y ↦ ?_)
  · exact ((continuous_halfSpaceNoiseStability
      (sub_sq_div_one_sub_sq_mem_Ioo hρ hs)).measurable.comp
      (measurable_ornsteinUhlenbeck_indicator hA s)).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    have ha := sub_sq_div_one_sub_sq_mem_Ioo hρ hs
    rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceNoiseStability_nonneg ha _)]
    exact halfSpaceNoiseStability_le_one ha _
  · intro s hs
    have ha := sub_sq_div_one_sub_sq_mem_Ioo hρ hs
    have hs' := mem_Ioo_of_mem_Icc_sqrt hρ hs
    have hu := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
    have h1 : ContinuousAt (fun s : ℝ ↦ ((ρ - s ^ 2) / (1 - s ^ 2),
        ornsteinUhlenbeck s (A.indicator 1) y)) s := by
      refine ContinuousAt.prodMk (hasDerivAt_sub_sq_div_one_sub_sq ρ hs').continuousAt ?_
      exact (continuousAt_ornsteinUhlenbeck_indicator hA (p := (s, y)) hs').comp
        (f := fun s : ℝ ↦ (s, y)) (by fun_prop)
    exact ((continuousAt_halfSpaceNoiseStability (p := ((ρ - s ^ 2) / (1 - s ^ 2),
      ornsteinUhlenbeck s (A.indicator 1) y)) ha hu).comp (f := fun s : ℝ ↦
        ((ρ - s ^ 2) / (1 - s ^ 2), ornsteinUhlenbeck s (A.indicator 1) y)) h1).continuousWithinAt

theorem abs_gradientOrnsteinUhlenbeck_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hs0 : 0 ≤ s)
    (y : EuclideanSpace ℝ (Fin n)) (hu : ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1)
    (i : Fin n) :
    |gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤
      s / √(1 - s ^ 2) * phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) := by
  have h1 := one_sub_sq_pos hs
  have hc := Real.sqrt_pos.2 h1
  refine abs_le_of_sq_le_sq ?_ (by have := phi_nonneg (normalQuantile
    (ornsteinUhlenbeck s (A.indicator 1) y)); positivity)
  refine le_trans ?_ ((sum_sq_gradientOrnsteinUhlenbeck_le hA hs y hu).trans (le_of_eq ?_))
  · exact Finset.single_le_sum (f := fun j ↦ gradientOrnsteinUhlenbeck s A y
      (EuclideanSpace.basisFun (Fin n) ℝ j) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · rw [mul_pow, div_pow, Real.sq_sqrt h1.le]

theorem abs_timeDerivativeOrnsteinUhlenbeck_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    (hu : ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1) :
    |timeDerivativeOrnsteinUhlenbeck s A y| ≤
      n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hc := Real.sqrt_pos.2 h1
  have hc2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have heq := mul_timeDerivativeOrnsteinUhlenbeck_eq hA hs' y
  have hg : ∀ i, |gradientOrnsteinUhlenbeck s A y (b i)| ≤ s / √(1 - s ^ 2) := by
    intro i
    refine (abs_gradientOrnsteinUhlenbeck_le hA hs' hs.1.le y hu i).trans ?_
    have := phi_le (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
    have := phi_zero_le_half
    have : 0 ≤ s / √(1 - s ^ 2) := by have := hs.1; positivity
    nlinarith
  have hh : ∀ i, |hessianOrnsteinUhlenbeck s A y (b i)| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) :=
    fun i ↦ abs_hessianOrnsteinUhlenbeck_le hs' y (b.orthonormal.1 i)
  have hb : ∀ i, |⟪b i, y⟫| ≤ ‖y‖ := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
  have hsum : |s * timeDerivativeOrnsteinUhlenbeck s A y| ≤
      n * (‖y‖ * (s / √(1 - s ^ 2))) + n * (2 * (s ^ 2 / (1 - s ^ 2))) := by
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.univ, |⟪b i, y⟫ * gradientOrnsteinUhlenbeck s A y (b i)| ≤
          ‖y‖ * (s / √(1 - s ^ 2)) := by
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hb i) (hg i) (abs_nonneg _) (norm_nonneg _)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ hh i).trans ?_
      simp
  rw [abs_mul, abs_of_pos hs.1] at hsum
  rw [← mul_le_mul_iff_of_pos_left hs.1]
  calc s * |timeDerivativeOrnsteinUhlenbeck s A y| ≤
      n * (‖y‖ * (s / √(1 - s ^ 2))) + n * (2 * (s ^ 2 / (1 - s ^ 2))) := hsum
    _ = s * (n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2)) := by ring

theorem hasDerivAt_semigroupInterpolation {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 √ρ) :
    HasDerivAt (semigroupInterpolation ρ A)
      (∫ y, (bivariateNormalDensity ((ρ - s₀ ^ 2) / (1 - s₀ ^ 2))
          (normalQuantile (ornsteinUhlenbeck s₀ (A.indicator 1) y)) *
            (-(2 * s₀ * (1 - ρ)) / (1 - s₀ ^ 2) ^ 2) +
        2 * normalCdf (√(1 - ((ρ - s₀ ^ 2) / (1 - s₀ ^ 2)) ^ 2) /
          (1 + (ρ - s₀ ^ 2) / (1 - s₀ ^ 2)) *
            normalQuantile (ornsteinUhlenbeck s₀ (A.indicator 1) y)) *
          timeDerivativeOrnsteinUhlenbeck s₀ A y) ∂γ[n]) s₀ := by
  set ε := min s₀ (√ρ - s₀)
  have hε : 0 < ε := lt_min hs₀.1 (by linarith [hs₀.2])
  have hball : ∀ s ∈ Metric.ball s₀ ε, s ∈ Ioo 0 √ρ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 := min_le_left s₀ (√ρ - s₀)
    have h2 := min_le_right s₀ (√ρ - s₀)
    exact ⟨by linarith, by linarith⟩
  have hIcc : ∀ s ∈ Metric.ball s₀ ε, s ∈ Icc 0 √ρ := fun s hs ↦
    ⟨(hball s hs).1.le, (hball s hs).2.le⟩
  have hρ1 : 0 < 1 - ρ := by linarith [hρ.2]
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsq : ∀ s ∈ Metric.ball s₀ ε, s ^ 2 ≤ ρ := by
    intro s hs
    have := pow_le_pow_left₀ (hball s hs).1.le (hball s hs).2.le 2
    rwa [Real.sq_sqrt hρ.1.le] at this
  set K := 1 / (2 * π * √(1 - ρ ^ 2)) * (2 / (1 - ρ) ^ 2) + 2 * (2 * n / (1 - ρ))
  set L := 2 * (n / √(1 - ρ))
  unfold semigroupInterpolation
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := γ[n])
    (F := fun s y ↦ halfSpaceNoiseStability ((ρ - s ^ 2) / (1 - s ^ 2))
      (ornsteinUhlenbeck s (A.indicator 1) y))
    (F' := fun s y ↦ bivariateNormalDensity ((ρ - s ^ 2) / (1 - s ^ 2))
          (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
            (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
        2 * normalCdf (√(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) /
          (1 + (ρ - s ^ 2) / (1 - s ^ 2)) *
            normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
          timeDerivativeOrnsteinUhlenbeck s A y)
    (bound := fun y : EuclideanSpace ℝ (Fin n) ↦ K + L * ‖y‖)
    (Metric.ball_mem_nhds s₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    exact ((continuous_halfSpaceNoiseStability (sub_sq_div_one_sub_sq_mem_Ioo hρ
      (hIcc s hs))).measurable.comp
        (measurable_ornsteinUhlenbeck_indicator hA s)).aestronglyMeasurable
  · have ha := sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s₀ (Metric.mem_ball_self hε))
    refine (integrable_const (1 : ℝ)).mono' ((continuous_halfSpaceNoiseStability ha).measurable.comp
      (measurable_ornsteinUhlenbeck_indicator hA s₀)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceNoiseStability_nonneg ha _)]
    exact halfSpaceNoiseStability_le_one ha _
  · have ha := sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s₀ (Metric.mem_ball_self hε))
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.add (Measurable.mul_const ?_ _) (Measurable.mul (Measurable.const_mul ?_ _)
      (measurable_timeDerivativeOrnsteinUhlenbeck hA s₀))
    · exact (continuous_bivariateNormalDensity_right ha).measurable.comp
        (measurable_normalQuantile.comp (measurable_ornsteinUhlenbeck_indicator hA s₀))
    · exact continuous_normalCdf.measurable.comp ((measurable_normalQuantile.comp
        (measurable_ornsteinUhlenbeck_indicator hA s₀)).const_mul _)
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hsI := hball s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hsI.1], lt_trans hsI.2 (sqrt_lt_one hρ)⟩
    have ha := sub_sq_div_one_sub_sq_mem_Icc hρ (hIcc s hs)
    have ha' := sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s hs)
    have hu := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
    have h1s : 1 - ρ ≤ 1 - s ^ 2 := by linarith [hsq s hs]
    have hs1 : s ≤ 1 := hs'.2.le
    have hd1 : bivariateNormalDensity ((ρ - s ^ 2) / (1 - s ^ 2))
        (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) ≤ 1 / (2 * π * √(1 - ρ ^ 2)) := by
      refine (bivariateNormalDensity_le ha' _).trans ?_
      have : 1 - ρ ^ 2 ≤ 1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2 := by
        have := pow_le_pow_left₀ ha.1 ha.2 2
        linarith
      gcongr
    have hd0 := (bivariateNormalDensity_pos ha' (normalQuantile
      (ornsteinUhlenbeck s (A.indicator 1) y))).le
    have hα : |-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2| ≤ 2 / (1 - ρ) ^ 2 := by
      have h1s' : 0 < 1 - s ^ 2 := by linarith
      rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hsI.1.le) hρ1.le),
        abs_of_pos (pow_pos h1s' 2)]
      have h2 : (1 - ρ) ^ 2 ≤ (1 - s ^ 2) ^ 2 := pow_le_pow_left₀ hρ1.le h1s 2
      rw [div_le_div_iff₀ (pow_pos h1s' 2) (pow_pos hρ1 2)]
      have : 2 * s * (1 - ρ) ≤ 2 := by nlinarith [hsI.1]
      nlinarith [sq_nonneg (1 - ρ)]
    have hΦ : |2 * normalCdf (√(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) /
        (1 + (ρ - s ^ 2) / (1 - s ^ 2)) * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))|
        ≤ 2 := by
      rw [abs_mul, abs_two, abs_of_nonneg (normalCdf_nonneg _)]
      linarith [normalCdf_le_one (√(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) /
        (1 + (ρ - s ^ 2) / (1 - s ^ 2)) * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))]
    have hT := abs_timeDerivativeOrnsteinUhlenbeck_le hA ⟨hsI.1, hs'.2⟩ y hu
    have hT' : |timeDerivativeOrnsteinUhlenbeck s A y| ≤ n / √(1 - ρ) * ‖y‖ + 2 * n / (1 - ρ) := by
      refine hT.trans ?_
      have hc : √(1 - ρ) ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt h1s
      have hcp : 0 < √(1 - ρ) := Real.sqrt_pos.2 hρ1
      have e1 : n * ‖y‖ / √(1 - s ^ 2) ≤ n / √(1 - ρ) * ‖y‖ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hcp hc
      have e2 : 2 * n * s / (1 - s ^ 2) ≤ 2 * n / (1 - ρ) := by
        rw [div_le_div_iff₀ (by linarith) hρ1]
        have h3 : s * (1 - ρ) ≤ 1 - s ^ 2 := by nlinarith [hsq s hs, hs1, hρ1, hsI.1]
        have : (0 : ℝ) ≤ 2 * n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 this]
      linarith
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hd0]
    have hy := norm_nonneg y
    calc bivariateNormalDensity ((ρ - s ^ 2) / (1 - s ^ 2))
          (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
          |-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2| + _ * |timeDerivativeOrnsteinUhlenbeck s A y|
        ≤ 1 / (2 * π * √(1 - ρ ^ 2)) * (2 / (1 - ρ) ^ 2) +
          2 * (n / √(1 - ρ) * ‖y‖ + 2 * n / (1 - ρ)) := by
          gcongr
      _ = K + L * ‖y‖ := by simp only [K, L]; ring
  · exact ((integrable_const K).add ((IsGaussian.integrable_id.norm).const_mul L))
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hsI := hball s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hsI.1], lt_trans hsI.2 (sqrt_lt_one hρ)⟩
    exact hasDerivAt_halfSpaceNoiseStability_comp (hasDerivAt_sub_sq_div_one_sub_sq ρ hs')
      (hasDerivAt_ornsteinUhlenbeck_time hA hs' y) (sub_sq_div_one_sub_sq_mem_Ioo hρ (hIcc s hs))
      (ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y)

theorem sqrt_one_sub_sq_div_one_add_nonneg {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    0 ≤ √(1 - a ^ 2) / (1 + a) := by
  have := ha.1
  positivity

theorem integrable_of_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ y, |f y| ≤ M) : Integrable f (γ[n]) :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)

theorem integral_mul_timeDerivative_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    s * ∫ y, 2 * normalCdf (√(1 - a ^ 2) / (1 + a) *
        normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
        timeDerivativeOrnsteinUhlenbeck s A y ∂γ[n] =
      ∫ y, 2 * (√(1 - a ^ 2) / (1 + a)) * phi (√(1 - a ^ 2) / (1 + a) *
          normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) /
          phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
        ∑ i, gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2
        ∂γ[n] := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hc := Real.sqrt_pos.2 h1
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set l := √(1 - a ^ 2) / (1 + a)
  have hl0 : 0 ≤ l := sqrt_one_sub_sq_div_one_add_nonneg ha
  have hl1 : l ≤ 1 := sqrt_one_sub_sq_div_one_add_le_one ha.1
  set u := ornsteinUhlenbeck s (A.indicator 1)
  have hu : ∀ y, u y ∈ Ioo 0 1 := fun y ↦ ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  have hum : Measurable u := measurable_ornsteinUhlenbeck_indicator hA s
  have hZm : Measurable fun y ↦ normalQuantile (u y) := measurable_normalQuantile.comp hum
  set P : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 2 * normalCdf (l * normalQuantile (u y))
  set R : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y))
  have hPm : Measurable P := (continuous_normalCdf.measurable.comp (hZm.const_mul l)).const_mul 2
  have hRm : Measurable R :=
    (((continuous_phi.measurable.comp (hZm.const_mul l)).const_mul (2 * l))).div
      (continuous_phi.measurable.comp hZm)
  have hP : ∀ y, |P y| ≤ 2 := by
    intro y
    simp only [P]
    rw [abs_mul, abs_two, abs_of_nonneg (normalCdf_nonneg _)]
    linarith [normalCdf_le_one (l * normalQuantile (u y))]
  set C := s / √(1 - s ^ 2)
  have hC : 0 ≤ C := by have := hs.1; positivity
  have hg : ∀ y i, |gradientOrnsteinUhlenbeck s A y (b i)| ≤ C * phi (normalQuantile (u y)) :=
    fun y i ↦ abs_gradientOrnsteinUhlenbeck_le hA hs' hs.1.le y (hu y) i
  have hg' : ∀ y i, |gradientOrnsteinUhlenbeck s A y (b i)| ≤ C := by
    intro y i
    refine (hg y i).trans ?_
    have := phi_le (normalQuantile (u y))
    have := phi_zero_le_half
    nlinarith
  have hh : ∀ y i, |hessianOrnsteinUhlenbeck s A y (b i)| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) :=
    fun y i ↦ abs_hessianOrnsteinUhlenbeck_le hs' y (b.orthonormal.1 i)
  have hRg : ∀ y i, |R y * gradientOrnsteinUhlenbeck s A y (b i) ^ 2| ≤ 2 * C ^ 2 := by
    intro y i
    have hZ := phi_pos (normalQuantile (u y))
    have hlZ := phi_pos (l * normalQuantile (u y))
    have hR0 : 0 ≤ R y := by simp only [R]; positivity
    rw [abs_mul, abs_of_nonneg hR0, abs_of_nonneg (sq_nonneg _)]
    have hsq : gradientOrnsteinUhlenbeck s A y (b i) ^ 2 ≤
        (C * phi (normalQuantile (u y))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg y i) 2
    have e1 : R y * (C * phi (normalQuantile (u y))) ^ 2 =
        2 * l * phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) * C ^ 2 := by
      simp only [R]
      field_simp
    have e2 : phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) ≤ 1 := by
      have := phi_le (l * normalQuantile (u y))
      have := phi_le (normalQuantile (u y))
      have := phi_zero_le_half
      nlinarith
    calc R y * gradientOrnsteinUhlenbeck s A y (b i) ^ 2 ≤
        R y * (C * phi (normalQuantile (u y))) ^ 2 := mul_le_mul_of_nonneg_left hsq hR0
      _ = 2 * l * phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) * C ^ 2 := e1
      _ ≤ 2 * 1 * 1 * C ^ 2 := by
          have : 0 ≤ C ^ 2 := sq_nonneg C
          have : 2 * l * phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) ≤
              2 * 1 * 1 := by
            have := phi_nonneg (l * normalQuantile (u y))
            nlinarith
          nlinarith
      _ = 2 * C ^ 2 := by ring
  have hgm : ∀ i, Measurable fun y ↦ gradientOrnsteinUhlenbeck s A y (b i) :=
    fun i ↦ measurable_gradientOrnsteinUhlenbeck hA s (b i)
  have hhm : ∀ i, Measurable fun y ↦ hessianOrnsteinUhlenbeck s A y (b i) :=
    fun i ↦ measurable_hessianOrnsteinUhlenbeck hA s (b i)
  have hibp : ∀ i, ∫ y, ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i))
      ∂γ[n] =
      ∫ y, (R y * gradientOrnsteinUhlenbeck s A y (b i) ^ 2 +
        P y * hessianOrnsteinUhlenbeck s A y (b i)) ∂γ[n] := by
    intro i
    refine integral_inner_mul_eq_integral_deriv (b.orthonormal.1 i) (hPm.mul (hgm i))
      (((hRm.mul ((hgm i).pow_const 2))).add (hPm.mul (hhm i))) (M := 2 * C)
      (M' := 2 * C ^ 2 + 2 * (2 * (s ^ 2 / (1 - s ^ 2)))) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) zero_le_two
    · refine (abs_add_le _ _).trans (add_le_add (hRg y i) ?_)
      rw [abs_mul]
      exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) zero_le_two
    · have hline := hasDerivAt_ornsteinUhlenbeck_line hA hs' y (b i)
      have hq := hasDerivAt_deriv_halfSpaceNoiseStability (a := a) (hu y)
      have hq' : HasDerivAt (fun q ↦ 2 * normalCdf (l * normalQuantile q)) (R y)
          (u (y + (0 : ℝ) • b i)) := by
        rw [zero_smul, add_zero]
        exact hq
      have h2 := hq'.comp 0 hline
      have h3 := h2.mul (hasDerivAt_gradientOrnsteinUhlenbeck_line hA hs' y (b.orthonormal.1 i))
      simp only [zero_smul, add_zero, Function.comp] at h3
      convert h3 using 1
      · ext θ
        simp only [P, Function.comp, Pi.mul_apply]
        ring
      · simp only [P]
        ring
  have hT : ∀ y, s * timeDerivativeOrnsteinUhlenbeck s A y =
      ∑ i, ⟪b i, y⟫ * gradientOrnsteinUhlenbeck s A y (b i) -
        ∑ i, hessianOrnsteinUhlenbeck s A y (b i) := fun y ↦
    mul_timeDerivativeOrnsteinUhlenbeck_eq hA hs' y
  have hint1 : ∀ i, Integrable (fun y ↦ ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i)))
      (γ[n]) := by
    intro i
    refine (integrable_inner_stdGaussian (b i)).mul_bdd (c := 2 * C)
      (hPm.mul (hgm i)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) zero_le_two
  have hint2 : ∀ i, Integrable (fun y ↦ P y * hessianOrnsteinUhlenbeck s A y (b i))
      (γ[n]) := by
    intro i
    refine integrable_of_abs_le (hPm.mul (hhm i)) (M := 2 * (2 * (s ^ 2 / (1 - s ^ 2))))
      fun y ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) zero_le_two
  have hint3 : ∀ i, Integrable (fun y ↦ R y * gradientOrnsteinUhlenbeck s A y (b i) ^ 2)
      (γ[n]) :=
    fun i ↦ integrable_of_abs_le (hRm.mul ((hgm i).pow_const 2)) (hRg · i)
  rw [← integral_const_mul]
  have e1 : (fun y ↦ s * (P y * timeDerivativeOrnsteinUhlenbeck s A y)) = fun y ↦
      ∑ i, ⟪b i, y⟫ * (P y * gradientOrnsteinUhlenbeck s A y (b i)) -
        ∑ i, P y * hessianOrnsteinUhlenbeck s A y (b i) := by
    ext y
    rw [show s * (P y * timeDerivativeOrnsteinUhlenbeck s A y) =
      P y * (s * timeDerivativeOrnsteinUhlenbeck s A y) by ring, hT y, mul_sub,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change ∫ y, s * (P y * timeDerivativeOrnsteinUhlenbeck s A y)
    ∂γ[n] = _
  rw [e1, integral_sub (integrable_finsetSum _ fun i _ ↦ hint1 i)
    (integrable_finsetSum _ fun i _ ↦ hint2 i), integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i]
  simp_rw [hibp]
  have hint4 : ∀ i, Integrable (fun y ↦ R y * gradientOrnsteinUhlenbeck s A y (b i) ^ 2 +
      P y * hessianOrnsteinUhlenbeck s A y (b i)) (γ[n]) :=
    fun i ↦ (hint3 i).add (hint2 i)
  rw [← integral_finsetSum _ fun i _ ↦ hint4 i,
    ← integral_finsetSum _ fun i _ ↦ hint2 i,
    ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint4 i)
      (integrable_finsetSum _ fun i _ ↦ hint2 i)]
  congr 1
  ext y
  rw [Finset.sum_add_distrib, add_sub_cancel_right, Finset.mul_sum]

theorem sqrt_one_sub_sq_sub_sq_div {ρ s : ℝ} (hρ : ρ < 1) (hs2 : s ^ 2 < 1)
    (h : 0 < 1 + ρ - 2 * s ^ 2) :
    √(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) = √(1 - ρ) * √(1 + ρ - 2 * s ^ 2) / (1 - s ^ 2) := by
  have h1 : 0 < 1 - s ^ 2 := by linarith
  have h3 : (√(1 - ρ) * √(1 + ρ - 2 * s ^ 2) / (1 - s ^ 2)) ^ 2 =
      (1 - ρ) * (1 + ρ - 2 * s ^ 2) / (1 - s ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt h.le]
  have h2 : 1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2 =
      (√(1 - ρ) * √(1 + ρ - 2 * s ^ 2) / (1 - s ^ 2)) ^ 2 := by
    rw [h3]
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by have := Real.sqrt_nonneg (1 - ρ); positivity)]

theorem sqrt_one_sub_sq_div_one_add_sub_sq_div {ρ s : ℝ} (hρ : ρ < 1) (hs2 : s ^ 2 < 1)
    (h : 0 < 1 + ρ - 2 * s ^ 2) :
    √(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) / (1 + (ρ - s ^ 2) / (1 - s ^ 2)) =
      √(1 - ρ) / √(1 + ρ - 2 * s ^ 2) := by
  have h1 : 0 < 1 - s ^ 2 := by linarith
  have hq := Real.sqrt_pos.2 h
  have hq2 : √(1 + ρ - 2 * s ^ 2) ^ 2 = 1 + ρ - 2 * s ^ 2 := Real.sq_sqrt h.le
  rw [sqrt_one_sub_sq_sub_sq_div hρ hs2 h]
  have : 1 + (ρ - s ^ 2) / (1 - s ^ 2) = (1 + ρ - 2 * s ^ 2) / (1 - s ^ 2) := by
    field_simp
    ring
  rw [this, div_div_div_cancel_right₀ h1.ne', div_eq_div_iff h.ne' hq.ne', mul_assoc, ← sq, hq2]

theorem phi_mul_div_add_div_eq {ρ s Z L G : ℝ} (hρ : ρ < 1) (hs : 0 < s) (hs2 : s ^ 2 < 1)
    (h : 0 < 1 + ρ - 2 * s ^ 2) (hZ : 0 < phi Z) :
    phi Z * L / √(1 - ((ρ - s ^ 2) / (1 - s ^ 2)) ^ 2) * (-(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2) +
      2 * (√(1 - ρ) / √(1 + ρ - 2 * s ^ 2)) * L / phi Z * G / s =
      -(2 * s * √(1 - ρ)) * (L * (phi Z - (1 - s ^ 2) * G / (s ^ 2 * phi Z)) /
        ((1 - s ^ 2) * √(1 + ρ - 2 * s ^ 2))) := by
  have h1 : 0 < 1 - s ^ 2 := by linarith
  have hp := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - ρ)
  have hq := Real.sqrt_pos.2 h
  have hp2 : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  rw [sqrt_one_sub_sq_sub_sq_div hρ hs2 h]
  set p := √(1 - ρ)
  set q := √(1 + ρ - 2 * s ^ 2)
  rw [← hp2]
  field_simp
  ring

theorem div_sum_sq_gradientOrnsteinUhlenbeck_le_phi {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n))
    (hu : ornsteinUhlenbeck s (A.indicator 1) y ∈ Ioo 0 1) :
    (1 - s ^ 2) * (∑ i, gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2) /
        (s ^ 2 * phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))) ≤
      phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hZ := phi_pos (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y))
  have h := sum_sq_gradientOrnsteinUhlenbeck_le hA hs' y hu
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1] at h
  nlinarith

noncomputable def interpolationDerivIntegrand (ρ s : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  phi (√(1 - ρ) / √(1 + ρ - 2 * s ^ 2) * normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) *
    (phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)) - (1 - s ^ 2) *
      (∑ i, gradientOrnsteinUhlenbeck s A y (EuclideanSpace.basisFun (Fin n) ℝ i) ^ 2) /
        (s ^ 2 * phi (normalQuantile (ornsteinUhlenbeck s (A.indicator 1) y)))) /
    ((1 - s ^ 2) * √(1 + ρ - 2 * s ^ 2))

theorem interpolationDerivIntegrand_nonneg {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : 0 < 1 + ρ - 2 * s ^ 2) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ interpolationDerivIntegrand ρ s A y := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1 := one_sub_sq_pos hs'
  have hu := ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  have hP := div_sum_sq_gradientOrnsteinUhlenbeck_le_phi hA hs y hu
  have hq := Real.sqrt_pos.2 h
  unfold interpolationDerivIntegrand
  refine div_nonneg (mul_nonneg (phi_nonneg _) (by linarith)) (by positivity)

theorem hasDerivAt_semigroupInterpolation_eq {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hA0 : 0 < (γ[n]).real A)
    (hA1 : (γ[n]).real A < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo 0 √ρ) :
    HasDerivAt (semigroupInterpolation ρ A)
      (-(2 * s * √(1 - ρ)) * ∫ y, interpolationDerivIntegrand ρ s A y
        ∂γ[n]) s := by
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 (sqrt_lt_one hρ)⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs1.2⟩
  have hsI : s ∈ Icc 0 √ρ := ⟨hs.1.le, hs.2.le⟩
  have h1 := one_sub_sq_pos hs'
  have hsq : s ^ 2 ≤ ρ := by
    have := pow_le_pow_left₀ hs.1.le hs.2.le 2
    rwa [Real.sq_sqrt hρ.1.le] at this
  have hs2 : s ^ 2 < 1 := by linarith [hρ.2]
  have hq0 : 0 < 1 + ρ - 2 * s ^ 2 := by linarith [hρ.1]
  have ha := sub_sq_div_one_sub_sq_mem_Icc hρ hsI
  have ha' := sub_sq_div_one_sub_sq_mem_Ioo hρ hsI
  have haIco : (ρ - s ^ 2) / (1 - s ^ 2) ∈ Ico (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2, hρ.2]⟩
  have hD := hasDerivAt_semigroupInterpolation hA hA0 hA1 hρ hs
  refine hD.congr_deriv ?_
  set α := (ρ - s ^ 2) / (1 - s ^ 2)
  set l := √(1 - α ^ 2) / (1 + α)
  set u := ornsteinUhlenbeck s (A.indicator 1)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hu : ∀ y, u y ∈ Ioo 0 1 := fun y ↦ ornsteinUhlenbeck_indicator_mem_Ioo hA hA0 hA1 hs' y
  have hum : Measurable u := measurable_ornsteinUhlenbeck_indicator hA s
  have hZm : Measurable fun y ↦ normalQuantile (u y) := measurable_normalQuantile.comp hum
  have hl : l = √(1 - ρ) / √(1 + ρ - 2 * s ^ 2) :=
    sqrt_one_sub_sq_div_one_add_sub_sq_div hρ.2 hs2 hq0
  have hl0 : 0 ≤ l := sqrt_one_sub_sq_div_one_add_nonneg haIco
  have hl1 : l ≤ 1 := sqrt_one_sub_sq_div_one_add_le_one haIco.1
  set SG : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i, gradientOrnsteinUhlenbeck s A y (b i) ^ 2
  have hSGm : Measurable SG := Finset.measurable_sum _ fun i _ ↦
    (measurable_gradientOrnsteinUhlenbeck hA s (b i)).pow_const 2
  have hSG : ∀ y, SG y ≤ s ^ 2 / (1 - s ^ 2) * phi (normalQuantile (u y)) ^ 2 :=
    fun y ↦ sum_sq_gradientOrnsteinUhlenbeck_le hA hs' y (hu y)
  have hSG0 : ∀ y, 0 ≤ SG y := fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  set α' := -(2 * s * (1 - ρ)) / (1 - s ^ 2) ^ 2
  set D1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    bivariateNormalDensity α (normalQuantile (u y)) * α'
  set D2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    2 * normalCdf (l * normalQuantile (u y)) * timeDerivativeOrnsteinUhlenbeck s A y
  set RS : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y)) * SG y
  have hD1 : Integrable D1 (γ[n]) := by
    refine integrable_of_abs_le
      (((continuous_bivariateNormalDensity_right ha').measurable.comp hZm).mul_const _)
      (M := 1 / (2 * π * √(1 - α ^ 2)) * |α'|) fun y ↦ ?_
    simp only [D1]
    rw [abs_mul, abs_of_pos (bivariateNormalDensity_pos ha' _)]
    exact mul_le_mul_of_nonneg_right (bivariateNormalDensity_le ha' _) (abs_nonneg _)
  have hD2 : Integrable D2 (γ[n]) := by
    have hb : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * (2 * n * s / (1 - s ^ 2)) +
        2 * (n / √(1 - s ^ 2)) * ‖y‖) (γ[n]) :=
      (integrable_const _).add ((IsGaussian.integrable_id.norm).const_mul _)
    refine hb.mono'
      (((continuous_normalCdf.measurable.comp (hZm.const_mul l)).const_mul 2).mul
        (measurable_timeDerivativeOrnsteinUhlenbeck hA s)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [D2]
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (normalCdf_nonneg _)]
    have hT := abs_timeDerivativeOrnsteinUhlenbeck_le hA hs1 y (hu y)
    have hc1 := normalCdf_le_one (l * normalQuantile (u y))
    have hc0 := normalCdf_nonneg (l * normalQuantile (u y))
    have : 2 * normalCdf (l * normalQuantile (u y)) * |timeDerivativeOrnsteinUhlenbeck s A y| ≤
        2 * (n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2)) := by
      have := abs_nonneg (timeDerivativeOrnsteinUhlenbeck s A y)
      nlinarith
    have e : 2 * (n * ‖y‖ / √(1 - s ^ 2) + 2 * n * s / (1 - s ^ 2)) =
        2 * (2 * n * s / (1 - s ^ 2)) + 2 * (n / √(1 - s ^ 2)) * ‖y‖ := by ring
    linarith
  have hRS : Integrable RS (γ[n]) := by
    refine integrable_of_abs_le
      ((((continuous_phi.measurable.comp (hZm.const_mul l)).const_mul (2 * l)).div
      (continuous_phi.measurable.comp hZm)).mul hSGm) (M := 2 * (s ^ 2 / (1 - s ^ 2))) fun y ↦ ?_
    have hZ := phi_pos (normalQuantile (u y))
    have hlZ := phi_pos (l * normalQuantile (u y))
    simp only [RS]
    have h0 : 0 ≤ 2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y)) * SG y := by
      have := hSG0 y
      positivity
    rw [abs_of_nonneg h0]
    have e1 : 2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y)) * SG y ≤
        2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y)) *
          (s ^ 2 / (1 - s ^ 2) * phi (normalQuantile (u y)) ^ 2) :=
      mul_le_mul_of_nonneg_left (hSG y) (by positivity)
    have e2 : 2 * l * phi (l * normalQuantile (u y)) / phi (normalQuantile (u y)) *
        (s ^ 2 / (1 - s ^ 2) * phi (normalQuantile (u y)) ^ 2) =
        2 * (s ^ 2 / (1 - s ^ 2)) * (l * phi (l * normalQuantile (u y)) *
          phi (normalQuantile (u y))) := by
      field_simp
    have e3 : l * phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) ≤ 1 := by
      have := phi_le (l * normalQuantile (u y))
      have := phi_le (normalQuantile (u y))
      have := phi_zero_le_half
      have : phi (l * normalQuantile (u y)) * phi (normalQuantile (u y)) ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (phi_nonneg (l * normalQuantile (u y)))
        (phi_nonneg (normalQuantile (u y)))]
    have : 0 ≤ 2 * (s ^ 2 / (1 - s ^ 2)) := by positivity
    nlinarith
  have hIBP := integral_mul_timeDerivative_eq hA hA0 hA1 hs1 haIco
  change ∫ y, (D1 y + D2 y) ∂γ[n] = _
  rw [integral_add hD1 hD2]
  have hD2eq : ∫ y, D2 y ∂γ[n] =
      (∫ y, RS y ∂γ[n]) / s := by
    rw [eq_div_iff hs.1.ne', mul_comm]
    exact hIBP
  rw [hD2eq, ← integral_div, ← integral_add hD1 (hRS.div_const s), ← integral_const_mul]
  congr 1
  ext y
  simp only [D1, RS, interpolationDerivIntegrand]
  rw [bivariateNormalDensity_eq ha', ← hl]
  have h := phi_mul_div_add_div_eq (Z := normalQuantile (u y))
    (L := phi (l * normalQuantile (u y))) (G := SG y) hρ.2 hs.1 hs2 hq0
    (phi_pos _)
  rw [← hl] at h
  rw [← h]

end B0070
