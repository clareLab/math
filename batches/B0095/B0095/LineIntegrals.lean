module

public import B0095.ContourLimit

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

theorem line_sub_eq (σ y t : ℝ) :
    ((σ : ℂ) + y * I) - t * I = (σ : ℂ) + ((y - t : ℝ) : ℂ) * I := by
  push_cast
  ring

theorem continuous_explicitFactor_line {x t σ : ℝ} (hx : 0 < x) (h1 : σ + 1 / 2 ≠ 0)
    (h2 : 3 / 2 - σ ≠ 0) : Continuous fun y : ℝ => explicitFactor x t ((σ : ℂ) + y * I) := by
  have hk := (continuous_mellinKernel_line h1 h2).comp
    (continuous_id.sub continuous_const : Continuous fun y : ℝ => y - t)
  refine Continuous.mul ?_ ?_
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  · refine hk.congr fun y => ?_
    simp only [Function.comp_apply, Pi.sub_apply, id_eq]
    rw [line_sub_eq]

theorem norm_explicitFactor_line_le {x t σ : ℝ} (hx : 0 < x) (h1 : 1 / 4 ≤ |σ + 1 / 2|)
    (h2 : 1 / 4 ≤ |3 / 2 - σ|) (y : ℝ) :
    ‖explicitFactor x t ((σ : ℂ) + y * I)‖ ≤ x ^ σ * (16 / (1 + (y - t) ^ 2)) := by
  rw [norm_explicitFactor hx, line_sub_eq]
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_left (norm_mellinKernel_line h1 h2 (y - t)) (by positivity)

theorem integrable_explicitFactor_line {x t σ : ℝ} (hx : 0 < x) (h1 : 1 / 4 ≤ |σ + 1 / 2|)
    (h2 : 1 / 4 ≤ |3 / 2 - σ|) :
    Integrable fun y : ℝ => explicitFactor x t ((σ : ℂ) + y * I) := by
  have h1' : σ + 1 / 2 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have h2' : 3 / 2 - σ ≠ 0 := fun h => by rw [h, abs_zero] at h2; norm_num at h2
  have hint : Integrable fun y : ℝ => x ^ σ * (16 * (1 + (y - t) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_sub_right t).const_mul 16).const_mul _
  refine hint.mono' (continuous_explicitFactor_line hx h1' h2').aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [← div_eq_mul_inv]
  exact norm_explicitFactor_line_le hx h1 h2 y

theorem continuous_explicitIntegrand_line {x t σ : ℝ} (hx : 0 < x)
    (hz : ∀ y : ℝ, riemannZeta ((σ : ℂ) + y * I) ≠ 0) (h1 : σ ≠ 1) (h2 : σ ≠ -(1 / 2))
    (h3 : σ < 3 / 2) :
    Continuous fun y : ℝ => explicitIntegrand x t ((σ : ℂ) + y * I) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hs1 : (σ : ℂ) + y * I ≠ 1 := fun h => h1 (by simpa using congrArg Complex.re h)
  have hs2 : (σ : ℂ) + y * I ≠ leftPole t := fun h => h2 (by
    have := congrArg Complex.re h
    simpa [leftPole] using this)
  have han := analyticAt_explicitIntegrand hx hs1 (hz y) hs2 (by simpa using h3)
  exact han.continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + y * I) (by fun_prop)

theorem cpow_ofReal_eq_exp {b : ℝ} (hb : 0 < b) (z : ℂ) :
    (b : ℂ) ^ z = Complex.exp (Real.log b * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'), ofReal_log hb.le]

theorem cpow_neg_mul_cpow {n x : ℝ} (hn : 0 < n) (hx : 0 < x) (w : ℂ) (t : ℝ) :
    (n : ℂ) ^ (-(w + t * I)) * (x : ℂ) ^ w =
      (n : ℂ) ^ (-(t : ℂ) * I) * ((n / x : ℝ) : ℂ) ^ (-w) := by
  rw [cpow_ofReal_eq_exp hn, cpow_ofReal_eq_exp hx, cpow_ofReal_eq_exp hn,
    cpow_ofReal_eq_exp (div_pos hn hx), ← Complex.exp_add, ← Complex.exp_add,
    Real.log_div hn.ne' hx.ne']
  congr 1
  push_cast
  ring

def primeSum (x t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n * mellinWeight (x / n) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)

theorem norm_term_vonMangoldt_line (n : ℕ) (y : ℝ) :
    ‖LSeries.term ↗Λ ((5 / 4 : ℝ) + y * I) n‖ = ‖LSeries.term ↗Λ ((5 / 4 : ℝ) : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp

theorem integral_term_mul_explicitFactor {x t : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ y : ℝ, LSeries.term ↗Λ ((5 / 4 : ℝ) + y * I) n * explicitFactor x t ((5 / 4 : ℝ) + y * I) =
      ((Real.pi * (Λ n * mellinWeight (x / n)) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : n ≠ 0 := hn.ne'
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt : ∀ v : ℝ, LSeries.term ↗Λ ((5 / 4 : ℝ) + (v + t : ℝ) * I) n *
      explicitFactor x t ((5 / 4 : ℝ) + (v + t : ℝ) * I) =
      ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) *
        (((n / x : ℝ) : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + v * I)) *
          mellinKernel ((5 / 4 : ℝ) + v * I)) := by
    intro v
    have hw : ((5 / 4 : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * I - t * I =
        ((5 / 4 : ℝ) : ℂ) + v * I := by
      push_cast
      ring
    have hs : ((5 / 4 : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * I =
        (((5 / 4 : ℝ) : ℂ) + v * I) + t * I := by
      push_cast
      ring
    have key := cpow_neg_mul_cpow hnr hx (((5 / 4 : ℝ) : ℂ) + v * I) t
    rw [Complex.ofReal_natCast] at key
    simp only [LSeries.term_of_ne_zero hn0, explicitFactor]
    rw [hw, hs, div_eq_mul_inv, ← cpow_neg]
    linear_combination (((Λ n : ℝ) : ℂ) * mellinKernel ((5 / 4 : ℝ) + v * I)) * key
  have hsub := integral_add_right_eq_self (μ := volume) (fun y : ℝ =>
    LSeries.term ↗Λ ((5 / 4 : ℝ) + y * I) n * explicitFactor x t ((5 / 4 : ℝ) + y * I)) t
  rw [← hsub]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_mellinKernel_right (div_pos hnr hx), inv_div]
  push_cast
  ring

theorem integral_explicitIntegrand_right {x t : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => explicitIntegrand x t ((5 / 4 : ℝ) + y * I)) ∧
      ∫ y : ℝ, explicitIntegrand x t ((5 / 4 : ℝ) + y * I) = Real.pi * primeSum x t := by
  have hφ := integrable_explicitFactor_line (x := x) (t := t) (σ := 5 / 4) hx
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  have hre : ∀ y : ℝ, 1 < (((5 / 4 : ℝ) : ℂ) + y * I).re := fun y => by simp; norm_num
  have hcont := continuous_explicitIntegrand_line (x := x) (t := t) (σ := 5 / 4) hx
    (fun y => riemannZeta_ne_zero_of_one_le_re (hre y).le) (by norm_num) (by norm_num)
    (by norm_num)
  have hint : Integrable (fun y : ℝ => explicitIntegrand x t ((5 / 4 : ℝ) + y * I)) := by
    refine (hφ.norm.const_mul (vonMangoldtSum (5 / 4))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [explicitIntegrand, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right
      (norm_logDeriv_riemannZeta_le (by norm_num) (by simp)) (norm_nonneg _)
  refine ⟨hint, ?_⟩
  set F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term ↗Λ ((5 / 4 : ℝ) + y * I) n * explicitFactor x t ((5 / 4 : ℝ) + y * I) with hF
  have hsumm : Summable fun n : ℕ => ‖LSeries.term ↗Λ ((5 / 4 : ℝ) : ℂ) n‖ :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)).norm
  have hpt : ∀ y : ℝ, explicitIntegrand x t ((5 / 4 : ℝ) + y * I) = ∑' n, F n y := by
    intro y
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hre y)
    have he : -logDeriv riemannZeta ((5 / 4 : ℝ) + y * I) = LSeries ↗Λ ((5 / 4 : ℝ) + y * I) := by
      rw [hL, logDeriv_apply]
      ring
    rw [explicitIntegrand, he, LSeries, ← tsum_mul_right]
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    refine (hφ.const_mul (LSeries.term ↗Λ ((5 / 4 : ℝ) : ℂ) n)).norm.mono' ?_
      (Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul ?_
        (continuous_explicitFactor_line hx (by norm_num) (by norm_num)))
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [LSeries.term_zero]
        exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn.ne']
        exact continuous_const.div (Continuous.const_cpow (by fun_prop)
          (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))) fun y => by
            rw [cpow_ne_zero_iff_of_exponent_ne_zero]
            · exact Nat.cast_ne_zero.mpr hn.ne'
            · intro h
              have := congrArg Complex.re h
              simp at this
    · simp only [hF, norm_mul, norm_term_vonMangoldt_line]
      exact le_rfl
  have hFnorm : ∀ n, ∫ y : ℝ, ‖F n y‖ = ‖LSeries.term ↗Λ ((5 / 4 : ℝ) : ℂ) n‖ *
      ∫ y : ℝ, ‖explicitFactor x t ((5 / 4 : ℝ) + y * I)‖ := by
    intro n
    simp only [hF, norm_mul, norm_term_vonMangoldt_line]
    exact integral_const_mul _ _
  have hsumint : Summable fun n => ∫ y : ℝ, ‖F n y‖ := by
    simp only [hFnorm]
    exact hsumm.mul_right _
  rw [integral_congr_ae (Eventually.of_forall hpt),
    ← integral_tsum_of_summable_integral_norm hFint hsumint, primeSum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [hF]
  simp only
  rw [integral_term_mul_explicitFactor hx n]
  push_cast
  ring

theorem integrable_log_div_one_add_sq :
    Integrable fun v : ℝ => Real.log (1 + |v|) / (1 + v ^ 2) := by
  have hint := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  refine (hint.const_mul 4).mono' ?_ (Eventually.of_forall fun v => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.div ?_ (by fun_prop) fun v => by positivity)
    exact (continuous_const.add continuous_abs).log fun v => (by positivity : (0 : ℝ) < 1 + |v|).ne'
  · set a := 1 + |v| with ha
    have ha1 : 1 ≤ a := by linarith [abs_nonneg v]
    have hlog : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div (x := a) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hden : a ^ 2 ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    have hpow : a ^ (-(3 / 2) : ℝ) * a ^ 2 = a ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 (by positivity)), Real.norm_eq_abs, ← ha,
      div_le_iff₀ (by positivity)]
    have hp : 0 ≤ a ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden hp]

end B0095
