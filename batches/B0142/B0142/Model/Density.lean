module

public import B0142.Gaussian.Shift
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

noncomputable def likelihoodRatio (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  exp (⟪x, y⟫ - ‖x‖ ^ 2 / 2)

theorem likelihoodRatio_pos (x y : EuclideanSpace ℝ (Fin d)) : 0 < likelihoodRatio x y :=
  exp_pos _

theorem likelihoodRatio_le (x y : EuclideanSpace ℝ (Fin d)) :
    likelihoodRatio x y ≤ exp (‖y‖ ^ 2 / 2) := by
  unfold likelihoodRatio
  refine exp_le_exp.2 ?_
  have h1 : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem continuous_likelihoodRatio :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      likelihoodRatio p.1 p.2) := by
  unfold likelihoodRatio
  fun_prop

theorem measurable_likelihoodRatio :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      likelihoodRatio p.1 p.2) :=
  continuous_likelihoodRatio.measurable

theorem lintegral_stdGaussian_comp_add (x : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h (x + z) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫⁻ y, h y * ENNReal.ofReal (likelihoodRatio x y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm : Measurable (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    measurable_toLp 2 (Fin d → ℝ)
  have hl : Measurable fun y ↦ ENNReal.ofReal (likelihoodRatio x y) :=
    (measurable_likelihoodRatio.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← map_pi_eq_stdGaussian, lintegral_map (f := fun z ↦ h (x + z))
    (hh.comp (measurable_const_add x)) hm,
    lintegral_map (f := fun y ↦ h y * ENNReal.ofReal (likelihoodRatio x y)) (hh.mul hl) hm]
  have key := lintegral_pi_comp_add d (ofLp x) (h := fun w ↦ h (toLp 2 w)) (hh.comp hm)
  have e1 : ∀ w : Fin d → ℝ, x + toLp 2 w = toLp 2 (ofLp x + w) := by
    intro w
    rw [WithLp.toLp_add, WithLp.toLp_ofLp]
  simp_rw [e1]
  rw [key]
  refine lintegral_congr fun w ↦ ?_
  congr 2
  unfold likelihoodRatio
  congr 1
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem lintegral_likelihoodRatio (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (likelihoodRatio x y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  have h := lintegral_stdGaussian_comp_add x (h := fun _ ↦ 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  exact h.symm

theorem integrable_likelihoodRatio (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (likelihoodRatio x) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨(measurable_likelihoodRatio.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ (likelihoodRatio_pos x y).le),
    lintegral_likelihoodRatio]
  exact ENNReal.one_lt_top

theorem integral_likelihoodRatio (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, likelihoodRatio x y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ (likelihoodRatio_pos x y).le)
    (integrable_likelihoodRatio x).aestronglyMeasurable, lintegral_likelihoodRatio]
  simp

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)} {χ : α → EuclideanSpace ℝ (Fin d)}

theorem measurable_likelihoodRatio_comp (hχ : Measurable χ) :
    Measurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ likelihoodRatio (χ p.1) p.2) :=
  measurable_likelihoodRatio.comp ((hχ.comp measurable_fst).prodMk measurable_snd)

theorem map_prod_add_eq_withDensity [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P) :
    P.map (fun ω ↦ (T ω, χ (T ω) + G ω)) =
      ((P.map T).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun p ↦ ENNReal.ofReal (likelihoodRatio (χ p.1) p.2)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hprod : P.map (fun ω ↦ (T ω, G ω)) = (P.map T).prod (P.map G) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hG.aemeasurable).1 hind.symm
  have hf : Measurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (p.1, χ p.1 + p.2)) :=
    measurable_fst.prodMk ((hχ.comp measurable_fst).add measurable_snd)
  have hcomp : (fun ω ↦ (T ω, χ (T ω) + G ω)) =
      (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (p.1, χ p.1 + p.2)) ∘ (fun ω ↦ (T ω, G ω)) := rfl
  have hk := (measurable_likelihoodRatio_comp hχ).ennreal_ofReal
  rw [hcomp, ← Measure.map_map hf (hT.prodMk hG), hprod, hGlaw]
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ hs, ← lintegral_indicator_one (hf hs),
    ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_one.indicator (hf hs))).aemeasurable,
    lintegral_prod _ (hk.indicator hs).aemeasurable]
  refine lintegral_congr fun τ ↦ ?_
  have h1 : ∀ z, ((fun p : α × EuclideanSpace ℝ (Fin d) ↦ (p.1, χ p.1 + p.2)) ⁻¹' s).indicator
      (1 : α × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (τ, z) =
      s.indicator (1 : α × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (τ, χ τ + z) := fun z ↦ by
    have hz : (τ, z) ∈ (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (p.1, χ p.1 + p.2)) ⁻¹' s ↔
        (τ, χ τ + z) ∈ s := Iff.rfl
    by_cases h : (τ, χ τ + z) ∈ s
    · rw [Set.indicator_of_mem (hz.2 h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (fun h' ↦ h (hz.1 h')), Set.indicator_of_notMem h]
  simp_rw [h1]
  rw [lintegral_stdGaussian_comp_add (χ τ) (h := fun y ↦ s.indicator 1 (τ, y))
    ((measurable_one.indicator hs).comp measurable_prodMk_left)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : (τ, y) ∈ s
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

theorem integrable_likelihoodRatio_prod [IsProbabilityMeasure P] (hT : Measurable T)
    (hχ : Measurable χ) :
    Integrable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ likelihoodRatio (χ p.1) p.2)
      ((P.map T).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  refine ⟨(measurable_likelihoodRatio_comp hχ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (likelihoodRatio_pos _ _).le),
    lintegral_prod _ (measurable_likelihoodRatio_comp hχ).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_likelihoodRatio]
  simp

theorem integrable_mul_likelihoodRatio [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : AEStronglyMeasurable W P) {C : ℝ} (hC : ∀ ω, |W ω| ≤ C)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ W ω * likelihoodRatio (X ω) y) P := by
  refine Integrable.of_bound (hW.mul ((measurable_likelihoodRatio.comp
    (hX.prodMk measurable_const)).aestronglyMeasurable)) (C * exp (‖y‖ ^ 2 / 2))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihoodRatio_pos _ _)]
  exact mul_le_mul (hC ω) (likelihoodRatio_le _ _) (likelihoodRatio_pos _ _).le
    ((abs_nonneg _).trans (hC ω))

theorem integral_comp_add_eq [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {F : α × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    ∫ ω, F (T ω, χ (T ω) + G ω) ∂P =
      ∫ y, ∫ ω, F (T ω, y) * likelihoodRatio (χ (T ω)) y ∂P
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hY : Measurable (fun ω ↦ (T ω, χ (T ω) + G ω)) := hT.prodMk ((hχ.comp hT).add hG)
  have hk := measurable_likelihoodRatio_comp hχ
  rw [← integral_map hY.aemeasurable hF.aestronglyMeasurable,
    map_prod_add_eq_withDensity hT hG hχ hGlaw hind,
    integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal
      (ae_of_all _ fun p ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (likelihoodRatio_pos _ _).le, smul_eq_mul]
  have hint : Integrable (fun p : α × EuclideanSpace ℝ (Fin d) ↦
      likelihoodRatio (χ p.1) p.2 * F p)
      ((P.map T).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    refine ((integrable_likelihoodRatio_prod hT hχ).const_mul C).mono'
      (hk.aestronglyMeasurable.mul hF.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (likelihoodRatio_pos _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC p) (likelihoodRatio_pos _ _).le
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  have hm : Measurable (fun x ↦ likelihoodRatio (χ x) y * F (x, y)) :=
    (hk.comp (measurable_id.prodMk measurable_const)).mul
      (hF.comp (measurable_id.prodMk measurable_const))
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  ring

theorem integrable_likelihoodRatio_comp [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ likelihoodRatio (X ω) y) P := by
  refine Integrable.of_bound ((measurable_likelihoodRatio.comp
    (hX.prodMk measurable_const)).aestronglyMeasurable) (exp (‖y‖ ^ 2 / 2))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (likelihoodRatio_pos _ _)]
  exact likelihoodRatio_le _ _

theorem map_add_apply_eq [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    P.map (fun ω ↦ χ (T ω) + G ω) s =
      P.map (fun ω ↦ (T ω, χ (T ω) + G ω)) (univ ×ˢ s) := by
  have hY : Measurable (fun ω ↦ χ (T ω) + G ω) := (hχ.comp hT).add hG
  have hY' : Measurable (fun ω ↦ (T ω, χ (T ω) + G ω)) := hT.prodMk hY
  rw [Measure.map_apply hY hs, Measure.map_apply hY' (MeasurableSet.univ.prod hs)]
  congr 1
  ext ω
  simp only [mem_preimage, mem_prod, mem_univ, true_and]

theorem setLIntegral_univ_prod {β δ : Type*} [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure β) (ν : Measure δ) [SFinite μ] [SFinite ν] {f : β × δ → ℝ≥0∞}
    (hf : Measurable f) (s : Set δ) :
    ∫⁻ p in univ ×ˢ s, f p ∂μ.prod ν = ∫⁻ y in s, ∫⁻ x, f (x, y) ∂μ ∂ν := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hf.aemeasurable]

theorem lintegral_map_likelihoodRatio [IsProbabilityMeasure P] (hT : Measurable T)
    (hχ : Measurable χ) (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ENNReal.ofReal (likelihoodRatio (χ x) y) ∂P.map T =
      ENNReal.ofReal (∫ ω, likelihoodRatio (χ (T ω)) y ∂P) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (likelihoodRatio (χ x) y)) :=
    (measurable_likelihoodRatio.comp (hχ.prodMk measurable_const)).ennreal_ofReal
  rw [lintegral_map hm hT]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_likelihoodRatio_comp (hχ.comp hT) y)
    (ae_of_all _ fun ω ↦ (likelihoodRatio_pos _ _).le)).symm

theorem map_add_eq_withDensity [IsProbabilityMeasure P] (hT : Measurable T)
    (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P) :
    P.map (fun ω ↦ χ (T ω) + G ω) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y ↦ ENNReal.ofReal (∫ ω, likelihoodRatio (χ (T ω)) y ∂P)) := by
  have hk : Measurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (likelihoodRatio (χ p.1) p.2)) :=
    (measurable_likelihoodRatio_comp hχ).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [map_add_apply_eq hT hG hχ hs, map_prod_add_eq_withDensity hT hG hχ hGlaw hind,
    withDensity_apply _ (MeasurableSet.univ.prod hs), withDensity_apply _ hs,
    setLIntegral_univ_prod _ _ hk s]
  exact setLIntegral_congr_fun hs fun y _ ↦ lintegral_map_likelihoodRatio hT hχ y

end B0142
