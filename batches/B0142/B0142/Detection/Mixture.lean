module

public import B0142.Gaussian.Shift
public import B0142.Statements.Main
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem gaussianReal_eq_withDensity (m : ℝ) :
    gaussianReal m 1 = (gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (exp (m * x - m ^ 2 / 2))) := by
  have h1 : gaussianReal m 1 = (gaussianReal 0 1).map (m + ·) := by
    rw [gaussianReal_map_const_add]
    simp
  ext A hA
  have key := lintegral_gaussianReal_comp_add m (h := A.indicator 1) (measurable_one.indicator hA)
  rw [h1, Measure.map_apply (measurable_const_add m) hA,
    ← lintegral_indicator_one (measurable_const_add m hA), withDensity_apply _ hA,
    ← lintegral_indicator hA]
  calc ∫⁻ z, ((m + ·) ⁻¹' A).indicator 1 z ∂gaussianReal 0 1
      = ∫⁻ z, A.indicator 1 (m + z) ∂gaussianReal 0 1 := by
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : m + z ∈ A
        · rw [Set.indicator_of_mem (show z ∈ (m + ·) ⁻¹' A from hz), Set.indicator_of_mem hz]
          rfl
        · rw [Set.indicator_of_notMem (show z ∉ (m + ·) ⁻¹' A from hz),
            Set.indicator_of_notMem hz]
    _ = _ := key
    _ = _ := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

noncomputable def mixtureDensity (a h x : ℝ) : ℝ :=
  2⁻¹ * (exp ((h + a) * x - (h + a) ^ 2 / 2) + exp ((h - a) * x - (h - a) ^ 2 / 2))

theorem mixtureDensity_nonneg (a h x : ℝ) : 0 ≤ mixtureDensity a h x := by
  unfold mixtureDensity
  positivity

theorem measurable_mixtureDensity (a h : ℝ) : Measurable (mixtureDensity a h) := by
  unfold mixtureDensity
  fun_prop

theorem integrable_exp_shift (c : ℝ) :
    Integrable (fun x ↦ exp (c * x - c ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).const_mul
    (exp (-(c ^ 2 / 2)))).congr (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [← exp_add]
  ring_nf

theorem integrable_mixtureDensity (a h : ℝ) :
    Integrable (mixtureDensity a h) (gaussianReal 0 1) :=
  ((integrable_exp_shift (h + a)).add (integrable_exp_shift (h - a))).const_mul 2⁻¹

theorem mixture_eq_withDensity (a h : ℝ) :
    (2⁻¹ : ℝ≥0∞) • gaussianReal (h + a) 1 + (2⁻¹ : ℝ≥0∞) • gaussianReal (h - a) 1 =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (mixtureDensity a h x)) := by
  have hm : ∀ c : ℝ, Measurable fun x : ℝ ↦ ENNReal.ofReal (exp (c * x - c ^ 2 / 2)) := by
    intro c
    fun_prop
  rw [gaussianReal_eq_withDensity (h + a), gaussianReal_eq_withDensity (h - a),
    ← withDensity_smul _ (hm _),
    ← withDensity_smul _ (hm _), ← withDensity_add_left ((hm _).const_smul _)]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixtureDensity]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, mul_add]

theorem mixtureDistance_eq (a h : ℝ) :
    mixtureDistance a h = (∫ x, |1 - mixtureDensity a h x| ∂gaussianReal 0 1) / 2 := by
  have hS : Integrable (fun x ↦ ENNReal.ofReal (mixtureDensity a h x)) (gaussianReal 0 1) := by
    refine ⟨(measurable_mixtureDensity a h).ennreal_ofReal.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_self]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mixtureDensity a h)
      (ae_of_all _ fun x ↦ mixtureDensity_nonneg a h x)]
    exact ENNReal.ofReal_lt_top
  unfold mixtureDistance totalVariation
  rw [mixture_eq_withDensity, tvDist_withDensity_self_eq_integral hS]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (mixtureDensity_nonneg a h x)]

theorem exp_shift_le {c K x : ℝ} (hc : |c| ≤ K) :
    exp (c * x - c ^ 2 / 2) ≤ exp (K * x) + exp (-K * x) := by
  have h1 : c * x - c ^ 2 / 2 ≤ K * |x| := by
    nlinarith [abs_mul c x, le_abs_self (c * x), abs_nonneg x, abs_nonneg c,
      mul_le_mul_of_nonneg_right hc (abs_nonneg x), sq_nonneg c]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1
    linarith [exp_le_exp.2 h1, exp_pos (-K * x)]
  · rw [abs_of_nonpos hx] at h1
    have : exp (c * x - c ^ 2 / 2) ≤ exp (-K * x) := exp_le_exp.2 (by linarith)
    linarith [exp_pos (K * x)]

theorem continuous_mixtureDistance (a : ℝ) : Continuous (mixtureDistance a) := by
  have e : mixtureDistance a = fun h ↦ (∫ x, |1 - mixtureDensity a h x| ∂gaussianReal 0 1) / 2 :=
    funext (mixtureDistance_eq a)
  rw [e]
  refine Continuous.div_const ?_ 2
  rw [continuous_iff_continuousAt]
  intro h₀
  set K := |h₀| + 1 + |a|
  have hb : Integrable (fun x : ℝ ↦ 1 + (exp (K * x) + exp (-K * x))) (gaussianReal 0 1) :=
    (integrable_const 1).add ((integrable_exp_mul_gaussianReal K).add
      (integrable_exp_mul_gaussianReal (-K)))
  refine continuousAt_of_dominated (bound := fun x ↦ 1 + (exp (K * x) + exp (-K * x)))
    (Eventually.of_forall fun h ↦ (Measurable.aestronglyMeasurable (by
      have hm := measurable_mixtureDensity a h
      fun_prop))) ?_ hb
    (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds h₀ one_pos] with h hh
    refine ae_of_all _ fun x ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hh
    have hK1 : |h + a| ≤ K := by
      have := abs_add_le h a
      have := abs_sub_abs_le_abs_sub h h₀
      simp only [K]
      linarith
    have hK2 : |h - a| ≤ K := by
      have := abs_sub h a
      have := abs_sub_abs_le_abs_sub h h₀
      simp only [K]
      linarith
    have h1 := exp_shift_le (x := x) hK1
    have h2 := exp_shift_le (x := x) hK2
    rw [Real.norm_eq_abs, abs_abs]
    have h3 := mixtureDensity_nonneg a h x
    have h4 : mixtureDensity a h x ≤ exp (K * x) + exp (-K * x) := by
      unfold mixtureDensity
      linarith
    rw [abs_le]
    constructor <;> linarith
  · unfold mixtureDensity
    fun_prop

theorem exists_mixtureDistance_eq_min {a : ℝ} (ha : 0 < a) :
    ∃ h ∈ Icc 0 a, mixtureDistance a h = minimalMixtureDistance a := by
  obtain ⟨h, hh, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ha.le)
    (continuous_mixtureDistance a).continuousOn
  refine ⟨h, hh, ?_⟩
  unfold minimalMixtureDistance
  refine (IsLeast.csInf_eq ⟨mem_image_of_mem _ hh, ?_⟩).symm
  rintro _ ⟨x, hx, rfl⟩
  exact hmin hx

end B0142
