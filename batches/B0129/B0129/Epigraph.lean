module

public import B0129.GaussianMoments
public import B0129.RayUnionIntervalSets
public import Mathlib.MeasureTheory.Group.Convolution

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace NNReal symmDiff
open B0070

theorem indicator_one_eq_of_iff {α β : Type*} {s : Set α} {t : Set β} {a : α} {b : β}
    (h : a ∈ s ↔ b ∈ t) : s.indicator (1 : α → ℝ) a = t.indicator 1 b := by
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, indicator_of_mem (h.1 ha)]
    rfl
  · rw [indicator_of_notMem ha, indicator_of_notMem fun hb ↦ ha (h.2 hb)]

theorem integral_stdGaussian_two {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (hi : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    ∫ x, F (x 0, x 1) ∂γ[2] = ∫ y, ∫ t, F (t, y) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ F (x 0, x 1) :=
    hF.comp ((continuous_euclidean_apply 0).measurable.prodMk
      (continuous_euclidean_apply 1).measurable)
  rw [integral_stdGaussian_eq_integral_pi hm.aestronglyMeasurable, ← integral_prod_symm F hi,
    ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).integral_comp' F]
  rfl

theorem map_prod_add_gaussianReal {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun q : ℝ × ℝ ↦ ρ * q.1 + √(1 - ρ ^ 2) * q.2) = gaussianReal 0 1 := by
  have hs : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  have h1 : (fun q : ℝ × ℝ ↦ ρ * q.1 + √(1 - ρ ^ 2) * q.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (fun t ↦ ρ * t) (fun t ↦ √(1 - ρ ^ 2) * t) :=
    rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  change (gaussianReal _ _) ∗ (gaussianReal _ _) = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, mul_one]
    rw [hs]
    ring

theorem integral_prod_add_gaussianReal {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {F : ℝ → ℝ}
    (hF : Measurable F) :
    ∫ q, F (ρ * q.1 + √(1 - ρ ^ 2) * q.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      ∫ t, F t ∂gaussianReal 0 1 := by
  conv_rhs => rw [← map_prod_add_gaussianReal hρ]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem integrable_prod_add_gaussianReal {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {F : ℝ → ℝ}
    (hF : Measurable F) (hi : Integrable F (gaussianReal 0 1)) :
    Integrable (fun q : ℝ × ℝ ↦ F (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [← map_prod_add_gaussianReal hρ] at hi
  exact (integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).1 hi

theorem integral_eq_zero_of_odd {F : ℝ → ℝ} (hF : ∀ t, F (-t) = -F t) :
    ∫ t, F t ∂gaussianReal 0 1 = 0 := by
  have hm : (gaussianReal 0 1).map (fun t ↦ -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h : ∫ t, F t ∂gaussianReal 0 1 = ∫ t, F (-t) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hm]
    exact integral_map_equiv (MeasurableEquiv.neg ℝ) F
  simp_rw [hF, integral_neg] at h
  linarith

theorem measurableSet_epigraph {p : ℝ → ℝ} (hp : Continuous p) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0} :=
  measurableSet_le (hp.comp (continuous_euclidean_apply 1)).measurable
    (continuous_euclidean_apply 0).measurable

theorem measurableSet_epigraph_prod {p : ℝ → ℝ} (hp : Continuous p) :
    MeasurableSet {q : ℝ × ℝ | p q.2 ≤ q.1} :=
  measurableSet_le (hp.comp continuous_snd).measurable measurable_fst

theorem integral_indicator_Ici_mul_eq (a : ℝ) (H : ℝ → ℝ) :
    ∫ t, (Ici a).indicator 1 t * H t ∂gaussianReal 0 1 = ∫ t in Ici a, H t * phi t := by
  rw [integral_gaussianReal_eq, ← integral_indicator measurableSet_Ici]
  congr 1
  funext t
  by_cases ht : t ∈ Ici a <;> simp [ht, mul_comm]

theorem stdGaussian_real_epigraph {p : ℝ → ℝ} (hp : Continuous p) :
    (γ[2]).real {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0} =
      ∫ y, (1 - normalCdf (p y)) ∂gaussianReal 0 1 := by
  have hS := measurableSet_epigraph_prod hp
  have h := integral_stdGaussian_two (F := {q : ℝ × ℝ | p q.2 ≤ q.1}.indicator 1)
    (measurable_const.indicator hS) ((integrable_const 1).indicator hS)
  rw [← integral_indicator_one (measurableSet_epigraph hp)]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · simp [Set.indicator_apply]
  · congr 1
    funext y
    rw [← integral_indicator_Ici_gaussianReal]
    congr 1

theorem setIntegral_epigraph_coord_zero {p : ℝ → ℝ} (hp : Continuous p) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0}, x 0 ∂γ[2] =
      ∫ y, phi (p y) ∂gaussianReal 0 1 := by
  have hS := measurableSet_epigraph_prod hp
  have hid : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
    simpa using integrable_pow_gaussianReal 1
  have h := integral_stdGaussian_two (F := {q : ℝ × ℝ | p q.2 ≤ q.1}.indicator (fun q ↦ q.1))
    (measurable_fst.indicator hS) ((hid.comp_fst (gaussianReal 0 1)).indicator hS)
  rw [← integral_indicator (measurableSet_epigraph hp)]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · simp [Set.indicator_apply]
  · congr 1
    funext y
    rw [← integral_indicator_Ici_mul_gaussianReal]
    congr 1
    funext t
    simp [Set.indicator_apply]

theorem setIntegral_epigraph_coord_one {p : ℝ → ℝ} (hp : Continuous p) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0}, x 1 ∂γ[2] =
      ∫ y, (1 - normalCdf (p y)) * y ∂gaussianReal 0 1 := by
  have hS := measurableSet_epigraph_prod hp
  have hid : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
    simpa using integrable_pow_gaussianReal 1
  have h := integral_stdGaussian_two (F := {q : ℝ × ℝ | p q.2 ≤ q.1}.indicator (fun q ↦ q.2))
    (measurable_snd.indicator hS) ((hid.comp_snd (gaussianReal 0 1)).indicator hS)
  rw [← integral_indicator (measurableSet_epigraph hp)]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · simp [Set.indicator_apply]
  · congr 1
    funext y
    rw [← integral_indicator_Ici_gaussianReal, ← integral_mul_const]
    congr 1
    funext t
    simp [Set.indicator_apply]

theorem integrable_normalCdf_affine_mul_phi (ρ q : ℝ) :
    Integrable fun t ↦ normalCdf ((ρ * t - q) / √(1 - ρ ^ 2)) * phi t :=
  integrable_phi.mono' (((continuous_normalCdf.comp (by fun_prop)).mul
    continuous_phi).measurable.aestronglyMeasurable) (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs]
      exact normalCdf_mul_phi_le ρ t q)

theorem orthantProbability_sub_left (ρ p₁ p₂ q : ℝ) :
    orthantProbability ρ p₁ q - orthantProbability ρ p₂ q =
      ∫ t in p₁..p₂, normalCdf ((ρ * t - q) / √(1 - ρ ^ 2)) * phi t :=
  intervalIntegral.integral_Ici_sub_Ici' (integrable_normalCdf_affine_mul_phi ρ q).integrableOn
    (integrable_normalCdf_affine_mul_phi ρ q).integrableOn

theorem orthantProbability_comm {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (p q : ℝ) :
    orthantProbability ρ p q = orthantProbability ρ q p := by
  rw [← integral_indicator_mul_ornsteinUhlenbeck_halfSpace_one hρ,
    ← integral_indicator_mul_ornsteinUhlenbeck_halfSpace_one hρ]
  exact integral_mul_ornsteinUhlenbeck_comm (linearGrowth_indicator (measurableSet_halfSpace _ _))
    (linearGrowth_indicator (measurableSet_halfSpace _ _)) ⟨hρ.1.le, hρ.2.le⟩

theorem abs_orthantProbability_le (ρ p q : ℝ) : |orthantProbability ρ p q| ≤ 1 := by
  unfold orthantProbability
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ici p))
    integrable_phi.integrableOn (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact normalCdf_mul_phi_le ρ x q)
  rw [Real.norm_eq_abs, integral_Ici_phi] at h
  linarith [normalCdf_nonneg p]

theorem measurable_orthantProbability (ρ : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ orthantProbability ρ q.1 q.2 := by
  have hS : MeasurableSet {r : (ℝ × ℝ) × ℝ | r.1.1 ≤ r.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hf : StronglyMeasurable fun r : (ℝ × ℝ) × ℝ ↦ {r : (ℝ × ℝ) × ℝ | r.1.1 ≤ r.2}.indicator
      (fun r ↦ normalCdf ((ρ * r.2 - r.1.2) / √(1 - ρ ^ 2)) * phi r.2) r :=
    (((continuous_normalCdf.comp (by fun_prop)).mul
      (continuous_phi.comp continuous_snd)).measurable.indicator hS).stronglyMeasurable
  convert (hf.integral_prod_right' (ν := volume)).measurable using 1
  funext q
  unfold orthantProbability
  rw [← integral_indicator measurableSet_Ici]
  congr 1

theorem ornsteinUhlenbeck_indicator_epigraph {p : ℝ → ℝ} (hp : Continuous p) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ornsteinUhlenbeck ρ ({x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0}.indicator 1) x =
      ∫ z, normalCdf ((ρ * x 0 - p (ρ * x 1 + √(1 - ρ ^ 2) * z)) / √(1 - ρ ^ 2))
        ∂gaussianReal 0 1 := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos_of_mem hρ)
  have hS : MeasurableSet {q : ℝ × ℝ |
      p (ρ * x 1 + √(1 - ρ ^ 2) * q.2) ≤ ρ * x 0 + √(1 - ρ ^ 2) * q.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h := integral_stdGaussian_two (F := {q : ℝ × ℝ |
      p (ρ * x 1 + √(1 - ρ ^ 2) * q.2) ≤ ρ * x 0 + √(1 - ρ ^ 2) * q.1}.indicator 1)
    (measurable_const.indicator hS) ((integrable_const (1 : ℝ)).indicator hS)
  unfold ornsteinUhlenbeck
  refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans (h.trans ?_)
  · exact indicator_one_eq_of_iff (by simp)
  · congr 1
    funext z
    have e : (fun t ↦ {q : ℝ × ℝ |
        p (ρ * x 1 + √(1 - ρ ^ 2) * q.2) ≤ ρ * x 0 + √(1 - ρ ^ 2) * q.1}.indicator
          (1 : ℝ × ℝ → ℝ) (t, z)) =
        (Ici ((p (ρ * x 1 + √(1 - ρ ^ 2) * z) - ρ * x 0) / √(1 - ρ ^ 2))).indicator 1 := by
      funext t
      have hiff : p (ρ * x 1 + √(1 - ρ ^ 2) * z) ≤ ρ * x 0 + √(1 - ρ ^ 2) * t ↔
          (p (ρ * x 1 + √(1 - ρ ^ 2) * z) - ρ * x 0) / √(1 - ρ ^ 2) ≤ t := by
        rw [div_le_iff₀ hs, mul_comm t]
        constructor <;> intro h <;> linarith
      simp only [Set.indicator_apply, mem_ofPred_eq, mem_Ici, Pi.one_apply, hiff]
    rw [e, integral_indicator_Ici_gaussianReal, ← normalCdf_neg]
    congr 1
    ring

theorem noiseStability_epigraph {p : ℝ → ℝ} (hp : Continuous p) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0} =
      ∫ q, orthantProbability ρ (p q.1) (p (ρ * q.1 + √(1 - ρ ^ 2) * q.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  obtain ⟨f, hf⟩ : ∃ f : (ℝ × ℝ) × ℝ → ℝ,
      f = fun r ↦ normalCdf ((ρ * r.1.1 - p (ρ * r.1.2 + √(1 - ρ ^ 2) * r.2)) /
        √(1 - ρ ^ 2)) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_normalCdf.comp (by fun_prop)
  have hf1 : ∀ r, |f r| ≤ 1 := fun r ↦ by
    rw [hf, abs_of_nonneg (normalCdf_nonneg _)]
    exact normalCdf_le_one _
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ → ℝ, Ψ = fun q ↦ ∫ z, f (q, z) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have hΨm : Measurable Ψ := by
    rw [hΨ]
    exact (hfc.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable
  have hΨ1 : ∀ q, |Ψ q| ≤ 1 := by
    intro q
    have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
      (f := fun z ↦ f (q, z)) (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf1 _)
    rw [hΨ]
    simpa using this
  have hS := measurableSet_epigraph_prod hp
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ,
      F = fun q ↦ {q : ℝ × ℝ | p q.2 ≤ q.1}.indicator 1 q * Ψ q := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact (measurable_const.indicator hS).mul hΨm
  have hFi : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine integrable_of_abs_le_one hFm.aestronglyMeasurable fun q ↦ ?_
    rw [hF, abs_mul]
    have : |{q : ℝ × ℝ | p q.2 ≤ q.1}.indicator (1 : ℝ × ℝ → ℝ) q| ≤ 1 := by
      by_cases hq : q ∈ {q : ℝ × ℝ | p q.2 ≤ q.1} <;> simp [hq]
    calc _ ≤ 1 * 1 := mul_le_mul this (hΨ1 q) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h := integral_stdGaussian_two hFm hFi
  have hl : Measurable fun q : ℝ × ℝ ↦ ρ * q.1 + √(1 - ρ ^ 2) * q.2 := by fun_prop
  have hU : Integrable (fun q : ℝ × ℝ ↦ orthantProbability ρ (p q.1)
      (p (ρ * q.1 + √(1 - ρ ^ 2) * q.2))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_of_abs_le_one ((measurable_orthantProbability ρ).comp
      ((hp.measurable.comp measurable_fst).prodMk
        (hp.measurable.comp hl))).aestronglyMeasurable
      (fun q ↦ abs_orthantProbability_le _ _ _)
  rw [integral_prod _ hU]
  unfold noiseStability
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · rw [ornsteinUhlenbeck_indicator_epigraph hp hρ x, hF, hΨ, hf]
    simp [Set.indicator_apply]
  · congr 1
    funext y
    have hint : Integrable (Function.uncurry fun t z ↦ (Ici (p y)).indicator 1 t *
        normalCdf ((ρ * t - p (ρ * y + √(1 - ρ ^ 2) * z)) / √(1 - ρ ^ 2)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine integrable_of_abs_le_one ?_ fun q ↦ ?_
      · exact (((measurable_const.indicator measurableSet_Ici).comp measurable_fst).mul
          (continuous_normalCdf.comp (by fun_prop)).measurable).aestronglyMeasurable
      · show |(Ici (p y)).indicator (1 : ℝ → ℝ) q.1 *
          normalCdf ((ρ * q.1 - p (ρ * y + √(1 - ρ ^ 2) * q.2)) / √(1 - ρ ^ 2))| ≤ 1
        rw [abs_mul]
        have h1 : |(Ici (p y)).indicator (1 : ℝ → ℝ) q.1| ≤ 1 := by
          by_cases hq : q.1 ∈ Ici (p y) <;> simp [hq]
        have h2 : |normalCdf ((ρ * q.1 - p (ρ * y + √(1 - ρ ^ 2) * q.2)) / √(1 - ρ ^ 2))| ≤ 1 := by
          rw [abs_of_nonneg (normalCdf_nonneg _)]
          exact normalCdf_le_one _
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have e1 : ∀ t, F (t, y) = ∫ z, (Ici (p y)).indicator 1 t *
        normalCdf ((ρ * t - p (ρ * y + √(1 - ρ ^ 2) * z)) / √(1 - ρ ^ 2)) ∂gaussianReal 0 1 := by
      intro t
      rw [integral_const_mul, hF, hΨ, hf]
      simp [Set.indicator_apply]
    simp_rw [e1]
    rw [integral_integral_swap hint]
    congr 1
    funext z
    rw [integral_indicator_Ici_mul_eq]
    rfl

theorem indicator_symmDiff_epigraph (p : ℝ → ℝ) (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ({x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0} ∆
        halfSpace (EuclideanSpace.single 0 1) b).indicator 1 x =
      |(Ici (p (x 1))).indicator 1 (x 0) - (Ici b).indicator (1 : ℝ → ℝ) (x 0)| := by
  simp only [Set.indicator_apply, halfSpace, inner_single_one,
    mem_Ici, Pi.one_apply]
  by_cases h1 : p (x 1) ≤ x 0 <;> by_cases h2 : b ≤ x 0 <;> simp [h1, h2, Set.mem_symmDiff]

theorem integral_abs_indicator_Ici_sub (a b : ℝ) :
    ∫ t, |(Ici a).indicator 1 t - (Ici b).indicator (1 : ℝ → ℝ) t| ∂gaussianReal 0 1 =
      |normalCdf a - normalCdf b| := by
  have i1 := integrable_indicator_Ici_gaussianReal a
  have i2 := integrable_indicator_Ici_gaussianReal b
  rcases le_total a b with hab | hab
  · have e : ∀ t, |(Ici a).indicator 1 t - (Ici b).indicator (1 : ℝ → ℝ) t| =
        (Ici a).indicator 1 t - (Ici b).indicator 1 t := by
      intro t
      refine abs_of_nonneg ?_
      by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t <;> simp [h1, h2]
      linarith
    simp_rw [e]
    rw [integral_sub i1 i2, integral_indicator_Ici_gaussianReal,
      integral_indicator_Ici_gaussianReal,
      abs_of_nonpos (by linarith [strictMono_normalCdf.monotone hab])]
    ring
  · have e : ∀ t, |(Ici a).indicator 1 t - (Ici b).indicator (1 : ℝ → ℝ) t| =
        (Ici b).indicator 1 t - (Ici a).indicator 1 t := by
      intro t
      rw [abs_sub_comm]
      refine abs_of_nonneg ?_
      by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t <;> simp [h1, h2]
      linarith
    simp_rw [e]
    rw [integral_sub i2 i1, integral_indicator_Ici_gaussianReal,
      integral_indicator_Ici_gaussianReal,
      abs_of_nonneg (by linarith [strictMono_normalCdf.monotone hab])]
    ring

theorem stdGaussian_real_symmDiff_epigraph {p : ℝ → ℝ} (hp : Continuous p) (b : ℝ) :
    (γ[2]).real ({x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0} ∆
        halfSpace (EuclideanSpace.single 0 1) b) =
      ∫ y, |normalCdf (p y) - normalCdf b| ∂gaussianReal 0 1 := by
  have hA := measurableSet_epigraph hp
  have hH := measurableSet_halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b
  have hS := measurableSet_epigraph_prod hp
  have hSb : MeasurableSet {q : ℝ × ℝ | b ≤ q.1} := measurableSet_le measurable_const measurable_fst
  have hm : Measurable fun q : ℝ × ℝ ↦ |(Ici (p q.2)).indicator 1 q.1 -
      (Ici b).indicator (1 : ℝ → ℝ) q.1| := by
    have e : (fun q : ℝ × ℝ ↦ |(Ici (p q.2)).indicator 1 q.1 -
        (Ici b).indicator (1 : ℝ → ℝ) q.1|) = fun q ↦
        |{q : ℝ × ℝ | p q.2 ≤ q.1}.indicator 1 q - {q : ℝ × ℝ | b ≤ q.1}.indicator 1 q| := by
      funext q
      simp [Set.indicator_apply]
    rw [e]
    exact continuous_abs.measurable.comp
      ((measurable_const.indicator hS).sub (measurable_const.indicator hSb))
  have hi : Integrable (fun q : ℝ × ℝ ↦ |(Ici (p q.2)).indicator 1 q.1 -
      (Ici b).indicator (1 : ℝ → ℝ) q.1|) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine integrable_of_abs_le_one hm.aestronglyMeasurable fun q ↦ ?_
    rw [abs_abs]
    by_cases h1 : p q.2 ≤ q.1 <;> by_cases h2 : b ≤ q.1 <;> simp [h1, h2]
  have h := integral_stdGaussian_two hm hi
  rw [← integral_indicator_one (hA.symmDiff hH)]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · exact indicator_symmDiff_epigraph p b x
  · congr 1
    funext y
    exact integral_abs_indicator_Ici_sub (p y) b

theorem integral_halfSpace_sub_epigraph_mul {p : ℝ → ℝ} (hp : Continuous p) (b : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ∫ x, ((halfSpace (EuclideanSpace.single 0 1) b).indicator 1 x -
        {x : EuclideanSpace ℝ (Fin 2) | p (x 1) ≤ x 0}.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace (EuclideanSpace.single 0 1) b).indicator 1) x ∂γ[2] =
      ∫ y, (∫ t in b..p y, normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) ∂gaussianReal 0 1 := by
  have he : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hS := measurableSet_epigraph_prod hp
  have hSb : MeasurableSet {q : ℝ × ℝ | b ≤ q.1} := measurableSet_le measurable_const measurable_fst
  have hG : Continuous fun t ↦ normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) :=
    continuous_normalCdf.comp (by fun_prop)
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun q ↦ ({q : ℝ × ℝ | b ≤ q.1}.indicator 1 q -
      {q : ℝ × ℝ | p q.2 ≤ q.1}.indicator 1 q) * normalCdf ((ρ * q.1 - b) / √(1 - ρ ^ 2)) :=
    ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact ((measurable_const.indicator hSb).sub (measurable_const.indicator hS)).mul
      (hG.measurable.comp measurable_fst)
  have hFi : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine integrable_of_abs_le_one hFm.aestronglyMeasurable fun q ↦ ?_
    have h0 := normalCdf_nonneg ((ρ * q.1 - b) / √(1 - ρ ^ 2))
    have h1 := normalCdf_le_one ((ρ * q.1 - b) / √(1 - ρ ^ 2))
    rw [hF]
    by_cases k1 : b ≤ q.1 <;> by_cases k2 : p q.2 ≤ q.1 <;>
      simp [k1, k2, abs_of_nonneg h0, h1]
  have h := integral_stdGaussian_two hFm hFi
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (h.trans ?_)
  · rw [ornsteinUhlenbeck_indicator_halfSpace he b hρ, inner_single_one, hF]
    simp [Set.indicator_apply, halfSpace, inner_single_one]
  · congr 1
    funext y
    have hGφ := integrable_normalCdf_affine_mul_phi ρ b
    have i1 : Integrable (fun t ↦ (Ici b).indicator 1 t *
        normalCdf ((ρ * t - b) / √(1 - ρ ^ 2))) (gaussianReal 0 1) :=
      integrable_of_abs_le_one (((measurable_const.indicator measurableSet_Ici).mul
        hG.measurable).aestronglyMeasurable) fun t ↦ by
          have h0 := normalCdf_nonneg ((ρ * t - b) / √(1 - ρ ^ 2))
          have h1 := normalCdf_le_one ((ρ * t - b) / √(1 - ρ ^ 2))
          by_cases k : b ≤ t <;> simp [k, abs_of_nonneg h0, h1]
    have i2 : Integrable (fun t ↦ (Ici (p y)).indicator 1 t *
        normalCdf ((ρ * t - b) / √(1 - ρ ^ 2))) (gaussianReal 0 1) :=
      integrable_of_abs_le_one (((measurable_const.indicator measurableSet_Ici).mul
        hG.measurable).aestronglyMeasurable) fun t ↦ by
          have h0 := normalCdf_nonneg ((ρ * t - b) / √(1 - ρ ^ 2))
          have h1 := normalCdf_le_one ((ρ * t - b) / √(1 - ρ ^ 2))
          by_cases k : p y ≤ t <;> simp [k, abs_of_nonneg h0, h1]
    have e : (fun t ↦ F (t, y)) = fun t ↦ (Ici b).indicator 1 t *
        normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) - (Ici (p y)).indicator 1 t *
          normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) := by
      funext t
      rw [hF]
      simp only [Set.indicator_apply, mem_ofPred_eq, mem_Ici, Pi.one_apply]
      ring
    rw [e, integral_sub i1 i2, integral_indicator_Ici_mul_eq, integral_indicator_Ici_mul_eq]
    exact intervalIntegral.integral_Ici_sub_Ici' hGφ.integrableOn hGφ.integrableOn

end B0129
