module

public import B0130.BivariateRectangle

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff Interval
open B0070

attribute [local fun_prop] continuous_normalCdf continuous_phi

theorem abs_indicator_one_sub_le {α : Type*} (s s' : Set α) (z : α) :
    |s.indicator (1 : α → ℝ) z - s'.indicator 1 z| ≤ 1 := by
  by_cases hz : z ∈ s <;> by_cases hz' : z ∈ s' <;> simp [hz, hz']

theorem indicator_sub_toLp_two (t c x y : ℝ) :
    (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (WithLp.toLp 2 ![x, y]) -
      {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1
        (WithLp.toLp 2 ![x, y]) =
      (Ici 0).indicator 1 x - (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x := by
  rw [indicator_halfSpace_toLp_two, indicator_parabolic_toLp_two]

theorem inner_single_zero_toLp_two (x y : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))⟫ = x := by
  rw [inner_single_apply_two]
  rfl

theorem measurable_indicator_halfSpace_sub_parabolic (t c : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
      (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z -
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z :=
  (measurable_const.indicator (measurableSet_halfSpace _ _)).sub
    (measurable_const.indicator (measurableSet_parabolic t c))

theorem ornsteinUhlenbeck_indicator_sub_parabolic {ρ : ℝ} (hρ : ρ ^ 2 < 1) (t c x y : ℝ) :
    ornsteinUhlenbeck ρ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
          {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z)
        (WithLp.toLp 2 ![x, y]) =
      ∫ w, (normalCdf ((t * ((ρ * y + √(1 - ρ ^ 2) * w) ^ 2 - 1) + c - ρ * x) / √(1 - ρ ^ 2)) -
        normalCdf (-(ρ * x) / √(1 - ρ ^ 2))) ∂gaussianReal 0 1 := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [ornsteinUhlenbeck_toLp_two (measurable_indicator_halfSpace_sub_parabolic t c)
    (fun z ↦ abs_indicator_one_sub_le _ _ z)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp_rw [indicator_sub_toLp_two]
  exact integral_indicator_sub_comp_affine (ρ * x) _ hs

theorem abs_ornsteinUhlenbeck_le_one {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ z, |f z| ≤ 1) (ρ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    |ornsteinUhlenbeck ρ f z| ≤ 1 := by
  unfold ornsteinUhlenbeck
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun w ↦ ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact hf _

theorem integral_mul_ornsteinUhlenbeck_parabolic {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (t c : ℝ) :
    ∫ z, ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) *
        ornsteinUhlenbeck ρ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
            {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) z
          ∂γ[2] =
      ∫ p, bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
        (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hfm := measurable_indicator_halfSpace_sub_parabolic t c
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) *
        ornsteinUhlenbeck ρ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
            {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) z)
      γ[2] :=
    integrable_of_abs_le_one ((hfm.mul (measurable_ornsteinUhlenbeck hfm ρ)).aestronglyMeasurable)
      fun z ↦ by
        rw [abs_mul]
        exact (mul_le_mul (abs_indicator_one_sub_le _ _ z)
          (abs_ornsteinUhlenbeck_le_one (fun z ↦ abs_indicator_one_sub_le _ _ z) ρ z)
          (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hP : Integrable (fun p : ℝ × ℝ ↦ bivariateNormalRectangle ρ (t * (p.1 ^ 2 - 1) + c)
      (t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_of_abs_le_one (((measurable_bivariateNormalRectangle ρ).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (t * (p.1 ^ 2 - 1) + c,
        t * ((ρ * p.1 + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c))).aestronglyMeasurable)
      fun p ↦ abs_bivariateNormalRectangle_le_one _ _ _
  rw [integral_stdGaussian_two hint, integral_prod _ hP]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [indicator_sub_toLp_two, ornsteinUhlenbeck_indicator_sub_parabolic hρ2 t c]
  simp_rw [← integral_const_mul]
  have hswap : Integrable (Function.uncurry fun x w : ℝ ↦
      ((Ici 0).indicator (1 : ℝ → ℝ) x - (Ici (t * (y ^ 2 - 1) + c)).indicator 1 x) *
        (normalCdf ((t * ((ρ * y + √(1 - ρ ^ 2) * w) ^ 2 - 1) + c - ρ * x) / √(1 - ρ ^ 2)) -
          normalCdf (-(ρ * x) / √(1 - ρ ^ 2))))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        ((Ici 0).indicator (1 : ℝ → ℝ) p.1 - (Ici (t * (y ^ 2 - 1) + c)).indicator 1 p.1) *
          (normalCdf ((t * ((ρ * y + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c - ρ * p.1) /
            √(1 - ρ ^ 2)) - normalCdf (-(ρ * p.1) / √(1 - ρ ^ 2))) :=
      (((measurable_const.indicator measurableSet_Ici).sub
        (measurable_const.indicator measurableSet_Ici)).comp measurable_fst).mul (by fun_prop)
    refine integrable_of_abs_le_one hm.aestronglyMeasurable fun p ↦ ?_
    change |((Ici 0).indicator (1 : ℝ → ℝ) p.1 - (Ici (t * (y ^ 2 - 1) + c)).indicator 1 p.1) *
      (normalCdf ((t * ((ρ * y + √(1 - ρ ^ 2) * p.2) ^ 2 - 1) + c - ρ * p.1) / √(1 - ρ ^ 2)) -
        normalCdf (-(ρ * p.1) / √(1 - ρ ^ 2)))| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (abs_indicator_sub_indicator_le _ _ _)
      (abs_normalCdf_sub_normalCdf_le_one _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [integral_integral_swap hswap]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  exact (bivariateNormalRectangle_eq_integral ρ _ _).symm

theorem integral_mul_ornsteinUhlenbeck_halfSpace_parabolic {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (t c : ℝ) :
    ∫ z, ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) *
        ornsteinUhlenbeck ρ
          ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1) z ∂γ[2] =
      ∫ y, (∫ x in (0 : ℝ)..(t * (y ^ 2 - 1) + c),
        normalCdf ((ρ * x - 0) / √(1 - ρ ^ 2)) * phi x) ∂gaussianReal 0 1 := by
  have hT : ∀ z, ornsteinUhlenbeck ρ
      ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1) z =
        normalCdf ((ρ * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z⟫ - 0) / √(1 - ρ ^ 2)) :=
    fun z ↦ ornsteinUhlenbeck_indicator_halfSpace (by simp) 0 ⟨by linarith, hρ1⟩ z
  simp_rw [hT]
  have hfm := measurable_indicator_halfSpace_sub_parabolic t c
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
        {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) *
        normalCdf ((ρ * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z⟫ - 0) / √(1 - ρ ^ 2)))
      γ[2] :=
    integrable_of_abs_le_one ((hfm.mul (by fun_prop)).aestronglyMeasurable) fun z ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_indicator_one_sub_le _ _ z) (abs_normalCdf_le_one _)
        (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [integral_stdGaussian_two hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [indicator_sub_toLp_two, inner_single_zero_toLp_two]
  exact integral_indicator_sub_mul_gaussianReal (by fun_prop) (fun x ↦ abs_normalCdf_le_one _) _

theorem indicator_symmDiff_eq_abs {α : Type*} (s s' : Set α) (z : α) :
    (s ∆ s').indicator (1 : α → ℝ) z = |s.indicator 1 z - s'.indicator 1 z| := by
  by_cases hz : z ∈ s <;> by_cases hz' : z ∈ s' <;> simp [mem_symmDiff, hz, hz']

theorem integral_indicator_sub_gaussianReal (k : ℝ) :
    ∫ x, ((Ici 0).indicator (1 : ℝ → ℝ) x - (Ici k).indicator 1 x) ∂gaussianReal 0 1 =
      normalCdf k - 1 / 2 := by
  have h := integral_indicator_sub_mul_gaussianReal (G := fun _ ↦ 1) continuous_const
    (fun _ ↦ le_of_eq (abs_one)) k
  simp only [mul_one, one_mul] at h
  rw [h, normalCdf_eq]
  ring

theorem integral_abs_indicator_sub_gaussianReal (k : ℝ) :
    ∫ x, |(Ici k).indicator (1 : ℝ → ℝ) x - (Ici 0).indicator 1 x| ∂gaussianReal 0 1 =
      |normalCdf k - 1 / 2| := by
  have h := integral_indicator_sub_gaussianReal k
  rcases le_total 0 k with hk | hk
  · have e : ∀ x, |(Ici k).indicator (1 : ℝ → ℝ) x - (Ici 0).indicator 1 x| =
        (Ici 0).indicator 1 x - (Ici k).indicator 1 x := by
      intro x
      by_cases h1 : k ≤ x
      · rw [indicator_of_mem (mem_Ici.2 h1), indicator_of_mem (mem_Ici.2 (hk.trans h1))]
        simp
      · rw [indicator_of_notMem (fun k' ↦ h1 (mem_Ici.1 k'))]
        by_cases h2 : 0 ≤ x
        · rw [indicator_of_mem (mem_Ici.2 h2)]
          simp
        · rw [indicator_of_notMem (fun k' ↦ h2 (mem_Ici.1 k'))]
          simp
    simp_rw [e]
    rw [h, abs_of_nonneg]
    have := strictMono_normalCdf.monotone hk
    rw [normalCdf_zero] at this
    linarith
  · have e : ∀ x, |(Ici k).indicator (1 : ℝ → ℝ) x - (Ici 0).indicator 1 x| =
        -((Ici 0).indicator 1 x - (Ici k).indicator 1 x) := by
      intro x
      by_cases h1 : 0 ≤ x
      · rw [indicator_of_mem (mem_Ici.2 h1), indicator_of_mem (mem_Ici.2 (hk.trans h1))]
        simp
      · rw [indicator_of_notMem (fun k' ↦ h1 (mem_Ici.1 k'))]
        by_cases h2 : k ≤ x
        · rw [indicator_of_mem (mem_Ici.2 h2)]
          simp
        · rw [indicator_of_notMem (fun k' ↦ h2 (mem_Ici.1 k'))]
          simp
    simp_rw [e]
    rw [integral_neg, h, abs_of_nonpos]
    have := strictMono_normalCdf.monotone hk
    rw [normalCdf_zero] at this
    linarith

theorem stdGaussian_real_symmDiff_parabolic (t c : ℝ) :
    (γ[2]).real ({z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} ∆
      halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
      ∫ y, |normalCdf (t * (y ^ 2 - 1) + c) - 1 / 2| ∂gaussianReal 0 1 := by
  have hm := (measurableSet_parabolic t c).symmDiff (measurableSet_halfSpace
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
  rw [← integral_indicator_one hm]
  simp_rw [indicator_symmDiff_eq_abs]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      |{z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z -
        (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z|) γ[2] := by
    refine integrable_of_abs_le_one (Measurable.aestronglyMeasurable ?_) fun z ↦ ?_
    · convert continuous_abs.measurable.comp
        (measurable_indicator_halfSpace_sub_parabolic t c) using 1
      funext z
      exact abs_sub_comm _ _
    · rw [abs_abs]
      exact abs_indicator_one_sub_le _ _ z
  rw [integral_stdGaussian_two hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [indicator_parabolic_toLp_two, indicator_halfSpace_toLp_two]
  exact integral_abs_indicator_sub_gaussianReal _

end B0130
