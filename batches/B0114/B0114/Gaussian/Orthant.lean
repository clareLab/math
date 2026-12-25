module

public import B0114.Flag.MultinomialLimit
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory Filter Topology Complex Set
open scoped ENNReal RealInnerProductSpace

noncomputable def planeProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u w : E) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![⟪u, x⟫, ⟪w, x⟫]
      map_add' := fun x y => by
        ext k
        fin_cases k <;> simp [inner_add_right]
      map_smul' := fun c x => by
        ext k
        fin_cases k <;> simp [real_inner_smul_right] }

theorem planeProjection_apply_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u w x : E) : planeProjection u w x 0 = ⟪u, x⟫ := by
  first
    | rfl

theorem planeProjection_apply_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u w x : E) : planeProjection u w x 1 = ⟪w, x⟫ := by
  first
    | rfl

theorem map_planeProjection_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫ = 0) :
    (stdGaussian E).map (planeProjection u w) = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 2))
  ext t
  rw [charFun_apply, integral_map (planeProjection u w).continuous.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ x : E, ⟪planeProjection u w x, t⟫ = ⟪x, t 0 • u + t 1 • w⟫ := by
    intro x
    rw [real_inner_eq_sum, Fin.sum_univ_two, planeProjection_apply_zero,
      planeProjection_apply_one, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm x u, real_inner_comm x w]
    ring
  have hn : ‖t 0 • u + t 1 • w‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      huw, hu, hw, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs]
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.ofReal_pow, hn,
    Complex.ofReal_pow]

theorem stdGaussian_plane_apply {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) {y | (y 0, y 1) ∈ T} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) T := by
  have hf : Measurable fun y : EuclideanSpace ℝ (Fin 2) => (y 0, y 1) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  change stdGaussian (EuclideanSpace ℝ (Fin 2)) ((fun y => (y 0, y 1)) ⁻¹' T) = _
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (WithLp.measurable_toLp 2 _)
    (hT.preimage hf)]
  have h := (measurePreserving_finTwoArrow (gaussianReal 0 1)).measure_preimage
    hT.nullMeasurableSet
  rw [← h]
  rfl

theorem gaussianPDF_mul_gaussianPDF (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF 0 1 y =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have h2 : (0 : ℝ) ≤ 2 * Real.pi * ((1 : NNReal) : ℝ) := by positivity
  have hsq : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ =
      (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2, NNReal.coe_one, mul_one]
  calc (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 /
        (2 * ((1 : NNReal) : ℝ))) * ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) =
        ((√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹) *
          (Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) *
            Real.exp (-(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) := by ring
    _ = _ := by
      rw [hsq, ← Real.exp_add, NNReal.coe_one]
      congr 2
      ring

theorem hasDerivAt_neg_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun r => -Real.exp (-r ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun r : ℝ => -r ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1
    push_cast
    ring
  have h2 := (h1.exp).neg
  convert h2 using 1
  ring

theorem tendsto_neg_exp_neg_sq_div_two :
    Tendsto (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => -r ^ 2 / 2) atTop atBot := by
    have := (tendsto_pow_atTop (two_ne_zero)).atTop_div_const (two_pos : (0 : ℝ) < 2)
    exact (tendsto_neg_atTop_atBot.comp this).congr fun r => by simp [neg_div]
  simpa using (Real.tendsto_exp_atBot.comp h).neg

theorem integral_mul_exp_neg_sq_div_two :
    ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
  have hcont : ContinuousWithinAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun r : ℝ => -Real.exp (-r ^ 2 / 2)).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun x _ => hasDerivAt_neg_exp_neg_sq_div_two x)
    (fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) tendsto_neg_exp_neg_sq_div_two]
  simp

theorem lintegral_mul_exp_neg_sq_div_two :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) = 1 := by
  have hcont : ContinuousWithinAt (fun r : ℝ => -Real.exp (-r ^ 2 / 2)) (Ici 0) 0 :=
    (by fun_prop : Continuous fun r : ℝ => -Real.exp (-r ^ 2 / 2)).continuousWithinAt
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) := fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg hcont (fun x _ => hasDerivAt_neg_exp_neg_sq_div_two x) hnn
      tendsto_neg_exp_neg_sq_div_two
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)),
    integral_mul_exp_neg_sq_div_two, ENNReal.ofReal_one]

theorem mem_sector_iff {α r θ : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (0 < r * Real.cos θ ∧ 0 < Real.cos α * (r * Real.cos θ) + Real.sin α * (r * Real.sin θ)) ↔
      θ ∈ Ioo (α - Real.pi / 2) (Real.pi / 2) := by
  have hcs : Real.cos α * (r * Real.cos θ) + Real.sin α * (r * Real.sin θ) =
      r * Real.cos (θ - α) := by
    rw [Real.cos_sub]
    ring
  rw [hcs, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
  obtain ⟨hθ1, hθ2⟩ := hθ
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : θ < Real.pi / 2 := by
      by_contra hc
      push Not at hc
      exact absurd h1 (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)))
    have hθ3 : -(Real.pi / 2) < θ := by
      rcases lt_or_ge (-(Real.pi / 2)) θ with h | h
      · exact h
      · rw [← Real.cos_neg] at h1
        exact absurd h1 (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
          (by linarith)))
    have hgt : α - Real.pi / 2 < θ := by
      by_contra hc
      push Not at hc
      have h3 : Real.cos (θ - α) = Real.cos (α - θ) := by
        rw [← Real.cos_neg, neg_sub]
      rw [h3] at h2
      exact absurd h2 (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith)))
    exact ⟨hgt, hlt⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩

theorem stdGaussian_sector {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {y | 0 < y 0 ∧ 0 < Real.cos α * y 0 + Real.sin α * y 1} =
      ENNReal.ofReal ((Real.pi - α) / (2 * Real.pi)) := by
  set T : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < Real.cos α * z.1 + Real.sin α * z.2} with hTdef
  have hT : MeasurableSet T := by
    have hlin : Measurable fun z : ℝ × ℝ => Real.cos α * z.1 + Real.sin α * z.2 := by
      fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const hlin)
  have hset : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧
      0 < Real.cos α * y 0 + Real.sin α * y 1} = {y | (y 0, y 1) ∈ T} := rfl
  rw [hset, stdGaussian_plane_apply hT, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod, withDensity_apply _ hT, ← lintegral_indicator hT,
    ← lintegral_comp_polarCoord_symm]
  set I : Set ℝ := Ioo (α - Real.pi / 2) (Real.pi / 2) with hIdef
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hcongr : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      T.indicator (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p) =
      ENNReal.ofReal (p.1 * ((2 * Real.pi)⁻¹ * Real.exp (-p.1 ^ 2 / 2))) *
        I.indicator 1 p.2 := by
    intro p hp
    rw [htarget] at hp
    obtain ⟨hr, hθ⟩ := hp
    have hr' : 0 < p.1 := hr
    have hsymm : polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
    rw [hsymm, smul_eq_mul]
    by_cases hmem : p.2 ∈ I
    · have hin : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ T :=
        (mem_sector_iff hα0 hαπ hr' hθ).mpr hmem
      simp only [indicator_of_mem hin, indicator_of_mem hmem, Pi.one_apply, mul_one]
      rw [gaussianPDF_mul_gaussianPDF, ← ENNReal.ofReal_mul hr'.le]
      congr 2
      have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      rw [this]
    · have hout : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∉ T :=
        fun h => hmem ((mem_sector_iff hα0 hαπ hr' hθ).mp h)
      simp only [indicator_of_notMem hout, indicator_of_notMem hmem, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, htarget,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod := lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
    (f := fun r => ENNReal.ofReal (r * ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2))))
    (g := I.indicator 1) (by fun_prop) ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
  rw [hprod, lintegral_indicator_one measurableSet_Ioo]
  have hfactor : ∀ r : ℝ, ENNReal.ofReal (r * ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2))) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) := by
    intro r
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_exp_neg_sq_div_two, mul_one,
    Measure.restrict_apply measurableSet_Ioo]
  have hsub : I ∩ Ioo (-Real.pi) Real.pi = I := by
    refine inter_eq_left.mpr fun θ hθ => ⟨?_, ?_⟩
    · have := hθ.1
      linarith
    · have := hθ.2
      linarith [Real.pi_pos]
  rw [hsub, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

end B0114
