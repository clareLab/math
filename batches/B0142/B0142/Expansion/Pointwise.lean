module

public import B0142.Model.Posterior
public import B0142.OneDim.Taylor
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} {W : Ω → EuclideanSpace ℝ (Fin d)}

theorem likelihoodRatio_smul (t : ℝ) (w y : EuclideanSpace ℝ (Fin d)) :
    likelihoodRatio (t • w) y = exp (t * ⟪w, y⟫ - t ^ 2 * ‖w‖ ^ 2 / 2) := by
  unfold likelihoodRatio
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem abs_inner_le_two_mul (hb : ∀ ω, ‖W ω‖ ≤ 2) (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    |⟪W ω, y⟫| ≤ 2 * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg y))

theorem abs_exponent_le (hb : ∀ ω, ‖W ω‖ ≤ 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ t * (2 * ‖y‖ + 2) := by
  have h1 := abs_inner_le_two_mul hb y ω
  have h2 : ‖W ω‖ ^ 2 ≤ 4 := by nlinarith [hb ω, norm_nonneg (W ω)]
  calc |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2|
      ≤ |t * ⟪W ω, y⟫| + |t ^ 2 * ‖W ω‖ ^ 2 / 2| := abs_sub _ _
    _ = t * |⟪W ω, y⟫| + t ^ 2 * ‖W ω‖ ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg ht0,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 * ‖W ω‖ ^ 2 / 2)]
    _ ≤ t * (2 * ‖y‖) + t * 2 := by
        have : t ^ 2 * ‖W ω‖ ^ 2 / 2 ≤ t * 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
    _ = t * (2 * ‖y‖ + 2) := by ring

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem marginalDensity_smul_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    marginalDensity P (fun ω ↦ t • W ω) y =
      ∫ ω, exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ∂P := by
  unfold marginalDensity
  simp_rw [likelihoodRatio_smul]

variable [IsProbabilityMeasure P]

theorem integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact hC ω)

theorem integral_inner_eq_zero (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) (y : EuclideanSpace ℝ (Fin d)) : ∫ ω, ⟪W ω, y⟫ ∂P = 0 := by
  have hi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 2 (ae_of_all _ hb)
  simp_rw [real_inner_comm y]
  rw [integral_inner hi y, h0, inner_zero_right]

theorem one_sub_le_marginalDensity_smul (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * t ^ 2 ≤ marginalDensity P (fun ω ↦ t • W ω) y := by
  rw [marginalDensity_smul_eq]
  have hA : Measurable fun ω ↦ ⟪W ω, y⟫ := hW.inner measurable_const
  have hB : Measurable fun ω ↦ ‖W ω‖ := hW.norm
  have hxm : Measurable fun ω ↦ t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2 := by fun_prop
  have hxb : ∀ ω, |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ |t| * (2 * ‖y‖) + t ^ 2 * 2 := by
    intro ω
    have h1 := abs_inner_le_two_mul hb y ω
    have h2 : ‖W ω‖ ^ 2 ≤ 4 := by nlinarith [hb ω, norm_nonneg (W ω)]
    calc |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2|
        ≤ |t * ⟪W ω, y⟫| + |t ^ 2 * ‖W ω‖ ^ 2 / 2| := abs_sub _ _
      _ = |t| * |⟪W ω, y⟫| + t ^ 2 * ‖W ω‖ ^ 2 / 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * ‖W ω‖ ^ 2 / 2)]
      _ ≤ |t| * (2 * ‖y‖) + t ^ 2 * 2 := by
          have : t ^ 2 * ‖W ω‖ ^ 2 / 2 ≤ t ^ 2 * 2 := by nlinarith [sq_nonneg t]
          nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
  have hix := integrable_of_abs_le (P := P) hxm hxb
  have hie : Integrable (fun ω ↦ exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)) P :=
    integrable_of_abs_le hxm.exp fun ω ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 ((le_abs_self _).trans (hxb ω))
  have hmono : ∫ ω, (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2 + 1) ∂P ≤
      ∫ ω, exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ∂P :=
    integral_mono (hix.add (integrable_const 1)) hie fun ω ↦ add_one_le_exp _
  have hiA := integrable_of_abs_le (P := P) hA (abs_inner_le_two_mul hb y)
  have hiB : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P :=
    integrable_of_abs_le (C := 4) (hB.pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hb ω, norm_nonneg (W ω)]
  have hB4 : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ 4 := by
    calc ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ ∫ _ω, (4 : ℝ) ∂P :=
          integral_mono hiB (integrable_const _) fun ω ↦ by nlinarith [hb ω, norm_nonneg (W ω)]
      _ = 4 := by simp
  rw [integral_add hix (integrable_const 1), integral_sub (hiA.const_mul t)
    ((hiB.const_mul (t ^ 2)).div_const 2), integral_const_mul, integral_div,
    integral_const_mul, integral_inner_eq_zero hW hb h0] at hmono
  simp only [mul_zero, zero_sub, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  nlinarith [sq_nonneg t]


theorem abs_marginalDensity_smul_sub_le (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    |marginalDensity P (fun ω ↦ t • W ω) y - 1 -
        t ^ 2 * (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P)| ≤
      t ^ 3 * ((2 * ‖y‖ + 2) ^ 3 * exp (2 * ‖y‖ + 2) + (4 * ‖y‖ + 2)) := by
  rw [marginalDensity_smul_eq]
  set c := 2 * ‖y‖ + 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : Measurable fun ω ↦ ⟪W ω, y⟫ := hW.inner measurable_const
  have hB : Measurable fun ω ↦ ‖W ω‖ := hW.norm
  have hxm : Measurable fun ω ↦ t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2 := by fun_prop
  have hxb := abs_exponent_le hb ht0 ht1 y
  have iE : Integrable (fun ω ↦ exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)) P :=
    integrable_of_abs_le (C := exp (t * c)) hxm.exp fun ω ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.2 ((le_abs_self _).trans (hxb ω))
  have hA2 : ∀ ω, ⟪W ω, y⟫ ^ 2 ≤ 4 * ‖y‖ ^ 2 := fun ω ↦ by
    have h1 := abs_inner_le_two_mul hb y ω
    nlinarith [abs_mul_abs_self ⟪W ω, y⟫, mul_self_le_mul_self (abs_nonneg _) h1]
  have hB4 : ∀ ω, ‖W ω‖ ^ 2 ≤ 4 := fun ω ↦ by nlinarith [hb ω, norm_nonneg (W ω)]
  have iA := integrable_of_abs_le (P := P) hA (abs_inner_le_two_mul hb y)
  have iB : Integrable (fun ω ↦ ⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) P :=
    integrable_of_abs_le (C := 4 * ‖y‖ ^ 2 + 4) ((hA.pow_const 2).sub (hB.pow_const 2))
      fun ω ↦ by
        rw [abs_le]
        constructor <;> nlinarith [hA2 ω, hB4 ω, sq_nonneg ⟪W ω, y⟫, sq_nonneg ‖W ω‖]
  have hD : ∫ ω, (exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
        t ^ 2 * (2⁻¹ * (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2)) - t * ⟪W ω, y⟫) ∂P =
      ∫ ω, exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ∂P - 1 -
        t ^ 2 * (2⁻¹ * ∫ ω, (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2) ∂P) - t * ∫ ω, ⟪W ω, y⟫ ∂P := by
    rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul]
    · simp
    · exact iE
    · exact integrable_const 1
    · exact iE.sub (integrable_const 1)
    · exact (iB.const_mul 2⁻¹).const_mul (t ^ 2)
    · exact (iE.sub (integrable_const 1)).sub ((iB.const_mul 2⁻¹).const_mul (t ^ 2))
    · exact iA.const_mul t
  rw [integral_inner_eq_zero hW hb h0, mul_zero, sub_zero] at hD
  rw [← hD]
  have hpt : ∀ ω, exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
      t ^ 2 * (2⁻¹ * (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2)) - t * ⟪W ω, y⟫ =
        (exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
          (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) -
            (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ^ 2 / 2) +
        t ^ 3 * (t * (‖W ω‖ ^ 2) ^ 2 / 8 - ⟪W ω, y⟫ * ‖W ω‖ ^ 2 / 2) := fun ω ↦ by ring
  have hbound : ∀ ω, ‖exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
      t ^ 2 * (2⁻¹ * (⟪W ω, y⟫ ^ 2 - ‖W ω‖ ^ 2)) - t * ⟪W ω, y⟫‖ ≤
        t ^ 3 * (c ^ 3 * exp c + (4 * ‖y‖ + 2)) := by
    intro ω
    rw [Real.norm_eq_abs, hpt]
    have hx := hxb ω
    have h1 := abs_exp_sub_taylor_le (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)
    have htc : t * c ≤ c := by nlinarith
    have h2 : |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ^ 3 *
        exp |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ t ^ 3 * (c ^ 3 * exp c) := by
      have h3 : |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ^ 3 ≤ (t * c) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hx 3
      have h4 : exp |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ exp c :=
        exp_le_exp.2 (hx.trans htc)
      calc _ ≤ (t * c) ^ 3 * exp c :=
            mul_le_mul h3 h4 (exp_pos _).le (by positivity)
        _ = t ^ 3 * (c ^ 3 * exp c) := by ring
    have h5 : |t * (‖W ω‖ ^ 2) ^ 2 / 8 - ⟪W ω, y⟫ * ‖W ω‖ ^ 2 / 2| ≤ 4 * ‖y‖ + 2 := by
      have hA1 := abs_inner_le_two_mul hb y ω
      have hB0 := sq_nonneg ‖W ω‖
      have hB' := hB4 ω
      have h6 : (‖W ω‖ ^ 2) ^ 2 ≤ 16 := by nlinarith
      have h7 : |⟪W ω, y⟫ * ‖W ω‖ ^ 2| ≤ 2 * ‖y‖ * 4 := by
        rw [abs_mul, abs_of_nonneg hB0]
        exact mul_le_mul hA1 hB' hB0 (by positivity)
      rw [abs_le] at h7 ⊢
      constructor <;> nlinarith
    calc _ ≤ |exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
            (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) -
              (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ^ 2 / 2| +
          |t ^ 3 * (t * (‖W ω‖ ^ 2) ^ 2 / 8 - ⟪W ω, y⟫ * ‖W ω‖ ^ 2 / 2)| := abs_add_le _ _
      _ ≤ t ^ 3 * (c ^ 3 * exp c) + t ^ 3 * (4 * ‖y‖ + 2) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 3)]
          exact add_le_add (h1.trans h2) (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = t ^ 3 * (c ^ 3 * exp c + (4 * ‖y‖ + 2)) := by ring
  have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hbound)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

theorem abs_likelihood_smul_sub_le (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 2)
    (h0 : ∫ ω, W ω ∂P = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    |∫ ω, ⟪e, W ω⟫ * likelihoodRatio (t • W ω) y ∂P - t * ∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P| ≤
      t ^ 2 * (2 * ((2 * ‖y‖ + 2) ^ 2 * exp (2 * ‖y‖ + 2)) + 4) := by
  simp_rw [likelihoodRatio_smul]
  set c := 2 * ‖y‖ + 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : Measurable fun ω ↦ ⟪W ω, y⟫ := hW.inner measurable_const
  have ha : Measurable fun ω ↦ ⟪e, W ω⟫ := measurable_const.inner hW
  have hB : Measurable fun ω ↦ ‖W ω‖ := hW.norm
  have hxm : Measurable fun ω ↦ t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2 := by fun_prop
  have hxb := abs_exponent_le hb ht0 ht1 y
  have ha2 : ∀ ω, |⟪e, W ω⟫| ≤ 2 := fun ω ↦
    (abs_real_inner_le_norm _ _).trans (by nlinarith [hb ω, norm_nonneg e, norm_nonneg (W ω)])
  have hA2 := abs_inner_le_two_mul hb y
  have hB4 : ∀ ω, ‖W ω‖ ^ 2 ≤ 4 := fun ω ↦ by nlinarith [hb ω, norm_nonneg (W ω)]
  have iaE : Integrable (fun ω ↦ ⟪e, W ω⟫ * exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)) P :=
    integrable_of_abs_le (C := 2 * exp (t * c)) (ha.mul hxm.exp) fun ω ↦ by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (ha2 ω) (exp_le_exp.2 ((le_abs_self _).trans (hxb ω))) (exp_pos _).le
        (by norm_num)
  have iaA : Integrable (fun ω ↦ ⟪e, W ω⟫ * ⟪W ω, y⟫) P :=
    integrable_of_abs_le (C := 2 * (2 * ‖y‖)) (ha.mul hA) fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (ha2 ω) (hA2 ω) (abs_nonneg _) (by norm_num)
  have ia : Integrable (fun ω ↦ ⟪e, W ω⟫) P := integrable_of_abs_le ha ha2
  have hW1 : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 2 (ae_of_all _ hb)
  have hint0 : ∫ ω, ⟪e, W ω⟫ ∂P = 0 := by rw [integral_inner hW1 e, h0, inner_zero_right]
  have hD : ∫ ω, (⟪e, W ω⟫ * exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) -
        t * (⟪e, W ω⟫ * ⟪W ω, y⟫) - ⟪e, W ω⟫) ∂P =
      ∫ ω, ⟪e, W ω⟫ * exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ∂P -
        t * ∫ ω, ⟪e, W ω⟫ * ⟪W ω, y⟫ ∂P - ∫ ω, ⟪e, W ω⟫ ∂P := by
    rw [integral_sub, integral_sub, integral_const_mul]
    · exact iaE
    · exact iaA.const_mul t
    · exact iaE.sub (iaA.const_mul t)
    · exact ia
  rw [hint0, sub_zero] at hD
  rw [← hD]
  have hbound : ∀ ω, ‖⟪e, W ω⟫ * exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) -
      t * (⟪e, W ω⟫ * ⟪W ω, y⟫) - ⟪e, W ω⟫‖ ≤ t ^ 2 * (2 * (c ^ 2 * exp c) + 4) := by
    intro ω
    rw [Real.norm_eq_abs]
    have hpt : ⟪e, W ω⟫ * exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) -
        t * (⟪e, W ω⟫ * ⟪W ω, y⟫) - ⟪e, W ω⟫ =
          ⟪e, W ω⟫ * (exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
            (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)) -
          t ^ 2 * (⟪e, W ω⟫ * ‖W ω‖ ^ 2 / 2) := by ring
    rw [hpt]
    have hx := hxb ω
    have h1 := abs_exp_sub_one_sub_le (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2)
    have htc : t * c ≤ c := by nlinarith
    have h2 : (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ^ 2 *
        exp |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ t ^ 2 * (c ^ 2 * exp c) := by
      have h3 : (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) ^ 2 ≤ (t * c) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h4 : exp |t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2| ≤ exp c :=
        exp_le_exp.2 (hx.trans htc)
      calc _ ≤ (t * c) ^ 2 * exp c := mul_le_mul h3 h4 (exp_pos _).le (by positivity)
        _ = t ^ 2 * (c ^ 2 * exp c) := by ring
    have h5 : |⟪e, W ω⟫ * ‖W ω‖ ^ 2 / 2| ≤ 4 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖W ω‖), abs_two]
      have := mul_le_mul (ha2 ω) (hB4 ω) (sq_nonneg _) (by norm_num)
      linarith
    calc _ ≤ |⟪e, W ω⟫ * (exp (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2) - 1 -
            (t * ⟪W ω, y⟫ - t ^ 2 * ‖W ω‖ ^ 2 / 2))| +
          |t ^ 2 * (⟪e, W ω⟫ * ‖W ω‖ ^ 2 / 2)| := abs_sub _ _
      _ ≤ 2 * (t ^ 2 * (c ^ 2 * exp c)) + t ^ 2 * 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
          exact add_le_add (mul_le_mul (ha2 ω) (h1.trans h2) (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left h5 (sq_nonneg t))
      _ = t ^ 2 * (2 * (c ^ 2 * exp c) + 4) := by ring
  have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hbound)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

end B0142
