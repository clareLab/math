module

public import B0142.Detection.Mixture
public import B0142.OneDim.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal Nat

theorem integrable_one_add_abs_pow_mul_exp (k : ℕ) (b : ℝ) :
    Integrable (fun z : ℝ ↦ (1 + |z|) ^ k * exp (b * |z|)) (gaussianReal 0 1) := by
  have i1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (b + 1)
  have i2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(b + 1))
  refine ((i1.add i2).const_mul (k ! * exp 1)).mono'
    (by fun_prop : Continuous fun z : ℝ ↦ (1 + |z|) ^ k * exp (b * |z|)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + |z|) ^ k ≤ k ! * exp (1 + |z|) := by
    have := pow_div_factorial_le_exp (1 + |z|) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : exp ((b + 1) * |z|) ≤ exp ((b + 1) * z) + exp (-(b + 1) * z) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      linarith [exp_pos (-(b + 1) * z)]
    · rw [abs_of_nonpos hz, show (b + 1) * -z = -(b + 1) * z by ring]
      linarith [exp_pos ((b + 1) * z)]
  simp only [Pi.add_apply]
  calc (1 + |z|) ^ k * exp (b * |z|) ≤ k ! * exp (1 + |z|) * exp (b * |z|) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = k ! * exp 1 * exp ((b + 1) * |z|) := by
        rw [show (b + 1) * |z| = |z| + b * |z| by ring, exp_add, exp_add]
        ring
    _ ≤ k ! * exp 1 * (exp ((b + 1) * z) + exp (-(b + 1) * z)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {f g : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hf2 : Integrable (fun z ↦ f z ^ 2) μ)
    (hg2 : Integrable (fun z ↦ g z ^ 2) μ) : Integrable (fun z ↦ f z * g z) μ := by
  refine (hf2.add hg2).mono' (hf.mul hg) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z), abs_nonneg (f z),
    abs_nonneg (g z)]

theorem integrable_exp_shift_sq (h : ℝ) :
    Integrable (fun z ↦ exp (h * z - h ^ 2 / 2) ^ 2) (gaussianReal 0 1) := by
  refine ((integrable_exp_shift (2 * h)).const_mul (exp (h ^ 2))).congr
    (ae_of_all _ fun z ↦ ?_)
  simp only
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  push_cast
  ring

variable {D : ℝ → ℝ}

theorem integral_gaussianReal_shift_eq (hD : Continuous D)
    (hD2 : Integrable (fun z ↦ D z ^ 2) (gaussianReal 0 1)) (h : ℝ) :
    Integrable (fun z ↦ D z * exp (h * z - h ^ 2 / 2)) (gaussianReal 0 1) ∧
      Integrable (fun z ↦ D (h + z)) (gaussianReal 0 1) ∧
      ∫ z, D (h + z) ∂gaussianReal 0 1 = ∫ z, D z * exp (h * z - h ^ 2 / 2) ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1
  have hρm : Continuous fun z : ℝ ↦ exp (h * z - h ^ 2 / 2) := by fun_prop
  have hi : Integrable (fun z ↦ D z * exp (h * z - h ^ 2 / 2)) γ :=
    integrable_mul_of_sq hD.aestronglyMeasurable hρm.aestronglyMeasurable hD2
      (integrable_exp_shift_sq h)
  refine ⟨hi, ?_, ?_⟩
  · refine ⟨(hD.comp (continuous_const.add continuous_id)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hm : Measurable fun y ↦ ‖D y‖ₑ := hD.measurable.eNorm
    rw [lintegral_gaussianReal_comp_add h hm]
    have e : ∀ y, ‖D y‖ₑ * ENNReal.ofReal (exp (h * y - h ^ 2 / 2)) =
        ‖D y * exp (h * y - h ^ 2 / 2)‖ₑ := by
      intro y
      rw [eNorm_mul, Real.eNorm_of_nonneg (exp_pos _).le]
    simp_rw [e]
    exact hi.2
  · have hmap : γ.map (h + ·) = γ.withDensity
        (fun x ↦ ENNReal.ofReal (exp (h * x - h ^ 2 / 2))) := by
      rw [← gaussianReal_eq_withDensity h, gaussianReal_map_const_add]
      simp
    rw [← integral_map (measurable_const_add h).aemeasurable hD.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul hρm.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

theorem abs_second_difference_sub_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (z : ℝ) :
    |(exp (h * z - h ^ 2 / 2) + exp (-h * z - (-h) ^ 2 / 2) - 2) / h ^ 2 - (z ^ 2 - 1)| ≤
      h * (1 / 4 + 2 * ((|z| + 1) ^ 3 * exp (|z| + 1))) := by
  set a := h * z - h ^ 2 / 2 with hadef
  set a' := -h * z - (-h) ^ 2 / 2 with hadef'
  have ra := abs_exp_sub_taylor_le a
  have ra' := abs_exp_sub_taylor_le a'
  have h3 : -(h * |z|) ≤ h * z := by nlinarith [neg_abs_le z]
  have h4 : h * z ≤ h * |z| := by nlinarith [le_abs_self z]
  have h5 : h ^ 2 / 2 ≤ h := by nlinarith
  have h6 : 0 ≤ h ^ 2 / 2 := by positivity
  have ha : |a| ≤ h * (|z| + 1) := by
    rw [abs_le]
    constructor <;> nlinarith
  have ha' : |a'| ≤ h * (|z| + 1) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hb : ∀ x : ℝ, |x| ≤ h * (|z| + 1) → |x| ^ 3 * exp |x| ≤
      h ^ 3 * ((|z| + 1) ^ 3 * exp (|z| + 1)) := by
    intro x hx
    have hx3 : |x| ^ 3 ≤ (h * (|z| + 1)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
    have hxe : exp |x| ≤ exp (|z| + 1) := exp_le_exp.2 (hx.trans (by nlinarith [abs_nonneg z]))
    calc |x| ^ 3 * exp |x| ≤ (h * (|z| + 1)) ^ 3 * exp (|z| + 1) :=
          mul_le_mul hx3 hxe (exp_pos _).le (by positivity)
      _ = h ^ 3 * ((|z| + 1) ^ 3 * exp (|z| + 1)) := by ring
  have e : (exp a + exp a' - 2) / h ^ 2 - (z ^ 2 - 1) =
      h ^ 2 / 4 + ((exp a - 1 - a - a ^ 2 / 2) + (exp a' - 1 - a' - a' ^ 2 / 2)) / h ^ 2 := by
    field_simp
    ring
  rw [e]
  have hh2 : 0 < h ^ 2 := by positivity
  set E := (|z| + 1) ^ 3 * exp (|z| + 1)
  have hE : 0 ≤ E := by positivity
  have hR : |((exp a - 1 - a - a ^ 2 / 2) + (exp a' - 1 - a' - a' ^ 2 / 2)) / h ^ 2| ≤
      2 * h * E := by
    rw [abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
    calc _ ≤ |exp a - 1 - a - a ^ 2 / 2| + |exp a' - 1 - a' - a' ^ 2 / 2| := abs_add_le _ _
      _ ≤ h ^ 3 * E + h ^ 3 * E := add_le_add (ra.trans (hb a ha)) (ra'.trans (hb a' ha'))
      _ = 2 * h * E * h ^ 2 := by ring
  calc _ ≤ |h ^ 2 / 4| + _ := abs_add_le _ _
    _ ≤ h / 4 + 2 * h * E := by
        rw [abs_of_nonneg (by positivity)]
        have : h ^ 2 ≤ h := by nlinarith
        linarith
    _ = h * (1 / 4 + 2 * E) := by ring

theorem integral_sq_sub_one_mul_nonneg (hD : ConvexOn ℝ univ D)
    (hD2 : Integrable (fun z ↦ D z ^ 2) (gaussianReal 0 1)) :
    0 ≤ ∫ z, (z ^ 2 - 1) * D z ∂gaussianReal 0 1 := by
  set γ := gaussianReal 0 1
  have hc : Continuous D := continuousOn_univ.1 (hD.continuousOn isOpen_univ)
  set k : ℝ → ℝ → ℝ := fun h z ↦
    (exp (h * z - h ^ 2 / 2) + exp (-h * z - (-h) ^ 2 / 2) - 2) / h ^ 2 with hk
  have hpos : ∀ h > 0, 0 ≤ ∫ z, D z * k h z ∂γ := by
    intro h hh
    obtain ⟨i1, j1, e1⟩ := integral_gaussianReal_shift_eq hc hD2 h
    obtain ⟨i2, j2, e2⟩ := integral_gaussianReal_shift_eq hc hD2 (-h)
    have hDi : Integrable D γ := by
      have := integrable_mul_of_sq (g := fun _ ↦ (1 : ℝ)) hc.aestronglyMeasurable
        aestronglyMeasurable_const hD2 (by simp) (μ := γ)
      simpa using this
    have hpt : ∀ z, 0 ≤ D (h + z) + D (-h + z) - 2 * D z := by
      intro z
      have := hD.2 (mem_univ (h + z)) (mem_univ (-h + z)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      have e : 1 / 2 * (h + z) + 1 / 2 * (-h + z) = z := by ring
      rw [e] at this
      linarith
    have hint : 0 ≤ ∫ z, (D (h + z) + D (-h + z) - 2 * D z) ∂γ := integral_nonneg hpt
    rw [integral_sub (f := fun z ↦ D (h + z) + D (-h + z)) (j1.add j2) (hDi.const_mul 2),
      integral_add j1 j2, integral_const_mul,
      e1, e2] at hint
    have hdiv : ∫ z, D z * k h z ∂γ = (∫ z, D z * exp (h * z - h ^ 2 / 2) ∂γ +
        ∫ z, D z * exp (-h * z - (-h) ^ 2 / 2) ∂γ - 2 * ∫ z, D z ∂γ) / h ^ 2 := by
      rw [← integral_add i1 i2, ← integral_const_mul, ← integral_sub (f := fun z ↦
        D z * exp (h * z - h ^ 2 / 2) + D z * exp (-h * z - (-h) ^ 2 / 2)) (i1.add i2)
        (hDi.const_mul 2), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [hk]
      ring
    rw [hdiv]
    exact div_nonneg hint (by positivity)
  set w : ℝ → ℝ := fun z ↦ (1 + |z|) ^ 3 * exp (|z|)
  have hw2 : Integrable (fun z ↦ w z ^ 2) γ := by
    refine (integrable_one_add_abs_pow_mul_exp 6 2).congr
      (ae_of_all _ fun z ↦ ?_)
    simp only [w]
    rw [mul_pow, ← pow_mul, ← exp_nat_mul]
    push_cast
    ring_nf
  have hwm : Continuous w := by fun_prop
  have hDw : Integrable (fun z ↦ D z * w z) γ :=
    integrable_mul_of_sq hc.aestronglyMeasurable hwm.aestronglyMeasurable hD2 hw2
  have hkb : ∀ h, 0 < h → h ≤ 1 → ∀ z, |k h z| ≤ 8 * w z := by
    intro h h0 h1 z
    have hb := abs_second_difference_sub_le h0 h1 z
    have hz := abs_nonneg z
    have e1 : exp (|z| + 1) ≤ 3 * exp |z| := by
      rw [exp_add]
      nlinarith [Real.exp_one_lt_d9, exp_pos |z|]
    have hw0 : (1 + |z|) ^ 2 ≤ w z := by
      simp only [w]
      have : (1 + |z|) ^ 2 ≤ (1 + |z|) ^ 3 := by nlinarith [sq_nonneg (1 + |z|)]
      calc (1 + |z|) ^ 2 ≤ (1 + |z|) ^ 3 * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_exp hz) (by positivity)
    have hE : (|z| + 1) ^ 3 * exp (|z| + 1) ≤ 3 * w z := by
      calc (|z| + 1) ^ 3 * exp (|z| + 1) ≤ (|z| + 1) ^ 3 * (3 * exp |z|) :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = 3 * w z := by
            simp only [w]
            ring
    have hzz : |z ^ 2 - 1| ≤ (1 + |z|) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_abs z]
    calc |k h z| ≤ |k h z - (z ^ 2 - 1)| + |z ^ 2 - 1| := by
          have := abs_add_le (k h z - (z ^ 2 - 1)) (z ^ 2 - 1)
          rwa [sub_add_cancel] at this
      _ ≤ h * (1 / 4 + 2 * ((|z| + 1) ^ 3 * exp (|z| + 1))) + (1 + |z|) ^ 2 := add_le_add hb hzz
      _ ≤ 1 * (1 / 4 + 2 * (3 * w z)) + w z := by
          gcongr
      _ ≤ 8 * w z := by nlinarith [sq_nonneg (1 + |z|)]
  have hlim : Tendsto (fun h ↦ ∫ z, D z * k h z ∂γ) (𝓝[>] 0)
      (𝓝 (∫ z, D z * (z ^ 2 - 1) ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ 8 * |D z * w z|)
      ?_ ?_ (hDw.abs.const_mul 8) ?_
    · exact Eventually.of_forall fun h ↦ (hc.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w z)]
      have := hkb h hh.1 hh.2 z
      nlinarith [abs_nonneg (D z)]
    · refine ae_of_all _ fun z ↦ ?_
      refine Tendsto.const_mul _ ?_
      have hz : Tendsto (fun h : ℝ ↦ h * (1 / 4 + 2 * ((|z| + 1) ^ 3 * exp (|z| + 1))))
          (𝓝[>] 0) (𝓝 0) := by
        have := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
          (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const
          (1 / 4 + 2 * ((|z| + 1) ^ 3 * exp (|z| + 1)))
        simpa using this
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hz)
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh
      rw [norm_norm, Real.norm_eq_abs]
      exact abs_second_difference_sub_le hh.1 hh.2 z
  have := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hpos h hh)
  simpa only [mul_comm] using this

end B0142
