module

public import B0142.Expansion.Limits
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology Function
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_sq_integral_eq {F : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Measurable (uncurry F)) {C : ℝ} (hC : ∀ ω y, |F ω y| ≤ C * (1 + ‖y‖) ^ 2) :
    ∫ y, (∫ ω, F ω y ∂P) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ ω, ∫ ω', ∫ y, F ω y * F ω' y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂P ∂P := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hsq : ∀ y, (∫ ω, F ω y ∂P) ^ 2 = ∫ p, F p.1 y * F p.2 y ∂(P.prod P) := fun y ↦ by
    rw [sq, integral_prod_mul (fun ω ↦ F ω y) (fun ω ↦ F ω y)]
  have hm : Measurable fun q : EuclideanSpace ℝ (Fin d) × (Ω × Ω) ↦ F q.2.1 q.1 * F q.2.2 q.1 :=
    (hF.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hF.comp (measurable_snd.snd.prodMk measurable_fst))
  have hi : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (Ω × Ω) ↦ F q.2.1 q.1 * F q.2.2 q.1)
      (γ.prod (P.prod P)) := by
    refine Integrable.mono' (((integrable_one_add_pow_mul_exp (d := d) 4 0).const_mul
      (C ^ 2)).comp_fst (P.prod P)) hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [zero_mul, exp_zero, mul_one, Real.norm_eq_abs, abs_mul]
    have h1 := hC q.2.1 q.1
    have h2 := hC q.2.2 q.1
    calc |F q.2.1 q.1| * |F q.2.2 q.1| ≤ (C * (1 + ‖q.1‖) ^ 2) * (C * (1 + ‖q.1‖) ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = C ^ 2 * (1 + ‖q.1‖) ^ 4 := by ring
  simp_rw [hsq]
  rw [integral_integral_swap (f := fun y (p : Ω × Ω) ↦ F p.1 y * F p.2 y) hi]
  exact integral_prod _ hi.integral_prod_right

theorem integral_integral_finset_sum {ι : Type*} (s : Finset ι) {g : ι → Ω → Ω → ℝ}
    (hg : ∀ i, Measurable (uncurry (g i))) {C : ℝ} (hC : ∀ i ω ω', |g i ω ω'| ≤ C) :
    ∑ i ∈ s, ∫ ω, ∫ ω', g i ω ω' ∂P ∂P = ∫ ω, ∫ ω', ∑ i ∈ s, g i ω ω' ∂P ∂P := by
  have hin : ∀ i ω, Integrable (fun ω' ↦ g i ω ω') P := fun i ω ↦
    Integrable.of_bound ((hg i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun ω' ↦ by rw [Real.norm_eq_abs]; exact hC i ω ω')
  have hout : ∀ i, Integrable (fun ω ↦ ∫ ω', g i ω ω' ∂P) P := fun i ↦ by
    refine Integrable.of_bound (hg i).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      C (ae_of_all _ fun ω ↦ ?_)
    have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
      (ae_of_all _ fun ω' ↦ (Real.norm_eq_abs _).trans_le (hC i ω ω'))
    simpa only [probReal_univ, mul_one] using this
  rw [← integral_finsetSum s fun i _ ↦ hout i]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact (integral_finsetSum s fun i _ ↦ hin i ω).symm

theorem integral_inner_sq_sub_mul (a b : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (⟪a, y⟫ ^ 2 - ‖a‖ ^ 2) * (⟪b, y⟫ ^ 2 - ‖b‖ ^ 2)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 * ⟪a, b⟫ ^ 2 := by
  have e : (fun y ↦ (⟪a, y⟫ ^ 2 - ‖a‖ ^ 2) * (⟪b, y⟫ ^ 2 - ‖b‖ ^ 2)) = fun y ↦
      ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 - ‖b‖ ^ 2 * ⟪a, y⟫ ^ 2 - ‖a‖ ^ 2 * ⟪b, y⟫ ^ 2 +
        ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    funext y
    ring
  have i1 : Integrable (fun y ↦ ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine ((integrable_pow_norm (E := EuclideanSpace ℝ (Fin d)) 4).const_mul
      (‖a‖ ^ 2 * ‖b‖ ^ 2)).mono' (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have ha := abs_real_inner_le_norm a y
    have hb := abs_real_inner_le_norm b y
    have ha2 : ⟪a, y⟫ ^ 2 ≤ (‖a‖ * ‖y‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : ⟪b, y⟫ ^ 2 ≤ (‖b‖ * ‖y‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 ≤ (‖a‖ * ‖y‖) ^ 2 * (‖b‖ * ‖y‖) ^ 2 :=
          mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _)
      _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖y‖ ^ 4 := by ring
  have i2 := integrable_inner_pow (E := EuclideanSpace ℝ (Fin d)) a 2
  have i3 := integrable_inner_pow (E := EuclideanSpace ℝ (Fin d)) b 2
  have i4 : Integrable (fun y ↦ ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 - ‖b‖ ^ 2 * ⟪a, y⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := i1.sub (i2.const_mul _)
  have i5 : Integrable (fun y ↦ ⟪a, y⟫ ^ 2 * ⟪b, y⟫ ^ 2 - ‖b‖ ^ 2 * ⟪a, y⟫ ^ 2 -
      ‖a‖ ^ 2 * ⟪b, y⟫ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) := i4.sub (i3.const_mul _)
  rw [e, integral_add i5 (integrable_const _), integral_sub i4 (i3.const_mul _),
    integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_sq_mul_inner_sq, integral_inner_sq, integral_inner_sq]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

variable {W : Ω → EuclideanSpace ℝ (Fin d)}

theorem integral_quadratic_sq_eq (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2) :
    ∫ y, (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P) ^ 2 / 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = (∫ ω, ∫ ω', ⟪W ω, W ω'⟫ ^ 2 ∂P ∂P) / 4 := by
  have hF : Measurable (uncurry fun ω (y : EuclideanSpace ℝ (Fin d)) ↦
      ⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) :=
    (((hW.comp measurable_fst).inner measurable_snd).pow_const 2).sub
      ((hW.comp measurable_fst).norm.pow_const 2)
  have hC : ∀ ω (y : EuclideanSpace ℝ (Fin d)),
      |⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2| ≤ 4 * (1 + ‖y‖) ^ 2 := by
    intro ω y
    have h1 := abs_inner_le_two_mul hb y ω
    have hA2 : ⟪W ω, y⟫ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
      nlinarith [abs_mul_abs_self ⟪W ω, y⟫, mul_self_le_mul_self (abs_nonneg _) h1]
    have hB4 : ‖W ω‖ ^ 2 ≤ 4 := by nlinarith [hb ω, norm_nonneg (W ω)]
    have hy := norm_nonneg y
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ⟪W ω, y⟫, sq_nonneg ‖W ω‖]
  have h := integral_sq_integral_eq (P := P) hF hC
  have e1 : ∀ y : EuclideanSpace ℝ (Fin d), (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P) ^ 2 / 2 =
      8⁻¹ * (∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P) ^ 2 := fun y ↦ by ring
  simp_rw [e1]
  rw [integral_const_mul, h]
  simp_rw [integral_inner_sq_sub_mul, integral_const_mul]
  ring

theorem sum_integral_sq_eq (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2) :
    ∑ j, ∫ y, (∫ ω, ⟪EuclideanSpace.basisFun (Fin d) ℝ j, W ω⟫ * ⟪W ω, y⟫ ∂P) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ∫ ω, ∫ ω', ⟪W ω, W ω'⟫ ^ 2 ∂P ∂P := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have he : ∀ j, ‖e j‖ = 1 := fun j ↦ e.orthonormal.1 j
  have ha : ∀ j ω, |⟪e j, W ω⟫| ≤ 2 := fun j ω ↦
    (abs_real_inner_le_norm _ _).trans (by rw [he j, one_mul]; exact hb ω)
  have step : ∀ j, ∫ y, (∫ ω, ⟪e j, W ω⟫ * ⟪W ω, y⟫ ∂P) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫ ω, ∫ ω', ⟪e j, W ω⟫ * ⟪e j, W ω'⟫ * ⟪W ω, W ω'⟫ ∂P ∂P := by
    intro j
    have hF : Measurable (uncurry fun ω (y : EuclideanSpace ℝ (Fin d)) ↦
        ⟪e j, W ω⟫ * ⟪W ω, y⟫) :=
      (measurable_const.inner (hW.comp measurable_fst)).mul
        ((hW.comp measurable_fst).inner measurable_snd)
    have hC : ∀ ω (y : EuclideanSpace ℝ (Fin d)),
        |⟪e j, W ω⟫ * ⟪W ω, y⟫| ≤ 4 * (1 + ‖y‖) ^ 2 := by
      intro ω y
      rw [abs_mul]
      have h1 := abs_inner_le_two_mul hb y ω
      have hy := norm_nonneg y
      calc |⟪e j, W ω⟫| * |⟪W ω, y⟫| ≤ 2 * (2 * ‖y‖) :=
            mul_le_mul (ha j ω) h1 (abs_nonneg _) (by norm_num)
        _ ≤ 4 * (1 + ‖y‖) ^ 2 := by nlinarith
    rw [integral_sq_integral_eq (P := P) hF hC]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ ?_))
    have e2 : (fun y ↦ ⟪e j, W ω⟫ * ⟪W ω, y⟫ * (⟪e j, W ω'⟫ * ⟪W ω', y⟫)) =
        fun y ↦ (⟪e j, W ω⟫ * ⟪e j, W ω'⟫) * (⟪W ω, y⟫ * ⟪W ω', y⟫) := by
      funext y
      ring
    simp only
    rw [e2, integral_const_mul, integral_inner_mul_inner]
  simp_rw [step]
  have hg : ∀ j, Measurable (uncurry fun ω ω' ↦ ⟪e j, W ω⟫ * ⟪e j, W ω'⟫ * ⟪W ω, W ω'⟫) :=
    fun j ↦ ((measurable_const.inner (hW.comp measurable_fst)).mul
      (measurable_const.inner (hW.comp measurable_snd))).mul
        ((hW.comp measurable_fst).inner (hW.comp measurable_snd))
  have hC : ∀ j ω ω', |⟪e j, W ω⟫ * ⟪e j, W ω'⟫ * ⟪W ω, W ω'⟫| ≤ 16 := by
    intro j ω ω'
    rw [abs_mul, abs_mul]
    have h3 : |⟪W ω, W ω'⟫| ≤ 4 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [hb ω, hb ω', norm_nonneg (W ω), norm_nonneg (W ω')]
    have h12 : |⟪e j, W ω⟫| * |⟪e j, W ω'⟫| ≤ 2 * 2 :=
      mul_le_mul (ha j ω) (ha j ω') (abs_nonneg _) (by norm_num)
    calc |⟪e j, W ω⟫| * |⟪e j, W ω'⟫| * |⟪W ω, W ω'⟫| ≤ (2 * 2) * 4 :=
          mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  rw [integral_integral_finset_sum (P := P) Finset.univ hg hC]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ ?_))
  simp only
  rw [← Finset.sum_mul]
  have hs : ∑ j, ⟪e j, W ω⟫ * ⟪e j, W ω'⟫ = ⟪W ω, W ω'⟫ := by
    rw [← e.sum_inner_mul_inner (W ω) (W ω')]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (e j) (W ω)]
  rw [hs, sq]

end B0142
