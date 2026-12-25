module

public import B0121.Increment.AngleIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

namespace B0121

open MeasureTheory Real Set
open scoped ENNReal

noncomputable def radialGammaIntegral (d : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (d + 1) * Real.exp (-r ^ 2 / 2)

theorem integrableOn_radialGamma (d : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
  have hs : (-1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hs
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only
  rw [Real.rpow_natCast]
  congr 2
  ring

theorem radialGammaIntegral_eq (d : ℕ) :
    radialGammaIntegral d = 2 ^ ((d : ℝ) / 2) * Gamma (((d : ℝ) + 2) / 2) := by
  have hq : (-1 : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (b := 1 / 2) (by norm_num) hq
    (by norm_num)
  have e : ∫ x in Ioi (0 : ℝ), x ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) =
      radialGammaIntegral d := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_two]
    congr 2
    ring
  rw [e] at h
  rw [h]
  have e1 : (((d + 1 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 2) / 2 := by
    push_cast
    ring
  rw [e1]
  have e2 : (1 / 2 : ℝ) ^ (-((d : ℝ) + 2) / 2) * (1 / 2) = 2 ^ ((d : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [show -(-((d : ℝ) + 2) / 2) = (d : ℝ) / 2 + 1 by ring, Real.rpow_add (by norm_num),
      Real.rpow_one]
    ring
  have e3 : -(((d + 1 : ℕ) : ℝ) + 1) / 2 = -((d : ℝ) + 2) / 2 := by
    push_cast
    ring
  rw [e3, e2]

theorem radialGammaIntegral_pos (d : ℕ) : 0 < radialGammaIntegral d := by
  rw [radialGammaIntegral_eq]
  exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))

theorem lintegral_halfPlane (d : ℕ) (hd : 1 ≤ d) (z c : ℝ) :
    ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ζ, ENNReal.ofReal (ρ ^ (d - 1) * max (z * ζ + ρ * c) 0 *
        Real.exp (-(ρ ^ 2 + ζ ^ 2) / 2)) =
      ENNReal.ofReal (radialGammaIntegral d) *
        ENNReal.ofReal (∫ t in (0 : ℝ)..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1)) := by
  set G : ℝ → ℝ → ℝ := fun x y ↦ y ^ (d - 1) * max (z * x + y * c) 0 *
    Real.exp (-(y ^ 2 + x ^ 2) / 2) with hG
  have hGc : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2 := by
    simp only [hG]
    fun_prop
  have hGm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (G p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hGc.measurable
  set Ψ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
    ENNReal.ofReal (G p.1 p.2) with hΨ
  have hΨm : Measurable Ψ :=
    ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).mul hGm
  have step1 : ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ ζ, ENNReal.ofReal (G ζ ρ) = ∫⁻ p, Ψ p := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hΨm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [hΨ, indicator_of_mem hy, one_mul]
    · simp only [hΨ, indicator_of_notMem hy, zero_mul, lintegral_zero]
  have step2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • Ψ (polarCoord.symm p) =
      ENNReal.ofReal (p.1 ^ (d + 1) * Real.exp (-p.1 ^ 2 / 2)) *
        (Ioo 0 π).indicator (fun θ ↦ ENNReal.ofReal (max (z * cos θ + c * sin θ) 0 *
          sin θ ^ (d - 1))) p.2 := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    have hθ : -π < θ ∧ θ < π := hp.2
    simp only [polarCoord_symm_apply, hΨ, hG, smul_eq_mul]
    by_cases hθ0 : θ ∈ Ioo 0 π
    · have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2
      simp only [indicator_of_mem (show r * sin θ ∈ Ioi (0 : ℝ) from mul_pos hr hs), one_mul,
        indicator_of_mem hθ0]
      rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : z * (r * cos θ) + r * sin θ * c = r * (z * cos θ + c * sin θ) := by ring
      have e2 : -((r * sin θ) ^ 2 + (r * cos θ) ^ 2) / 2 = -r ^ 2 / 2 := by
        have := sin_sq_add_cos_sq θ
        linear_combination (-r ^ 2 / 2) * this
      have e3 : max (r * (z * cos θ + c * sin θ)) 0 = r * max (z * cos θ + c * sin θ) 0 := by
        rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
      have e4 : r ^ (d + 1) = r * r ^ (d - 1) * r := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, ← pow_succ']
      rw [e1, e2, e3, mul_pow, e4]
      ring
    · have hs : sin θ ≤ 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hθ0
        rcases hθ0 with h | h
        · exact sin_nonpos_of_nonpos_of_neg_pi_le h hθ.1.le
        · exact absurd hθ.2 (not_lt.2 h)
      simp only [indicator_of_notMem (show r * sin θ ∉ Ioi (0 : ℝ) from
        fun h ↦ absurd (mul_nonpos_of_nonneg_of_nonpos hr.le hs) (not_le.2 (mem_Ioi.1 h))),
        indicator_of_notMem hθ0, zero_mul, mul_zero]
  have hF1 : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (d + 1) * Real.exp (-r ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ (d + 1) * Real.exp (-r ^ 2 / 2)).measurable
  have hF2 : Measurable ((Ioo 0 π).indicator fun θ ↦
      ENNReal.ofReal (max (z * cos θ + c * sin θ) 0 * sin θ ^ (d - 1))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun θ : ℝ ↦
      max (z * cos θ + c * sin θ) 0 * sin θ ^ (d - 1)).measurable).indicator measurableSet_Ioo
  have step3 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • Ψ (polarCoord.symm p) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-r ^ 2 / 2))) *
        ∫⁻ θ in Ioo (-π) π, (Ioo 0 π).indicator (fun θ ↦
          ENNReal.ofReal (max (z * cos θ + c * sin θ) 0 * sin θ ^ (d - 1))) θ := by
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet step2, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul hF1.aemeasurable hF2.aemeasurable]
  have step4 : ∫⁻ θ in Ioo (-π) π, (Ioo 0 π).indicator (fun θ ↦
      ENNReal.ofReal (max (z * cos θ + c * sin θ) 0 * sin θ ^ (d - 1))) θ =
      ENNReal.ofReal (∫ t in (0 : ℝ)..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1)) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl),
      setLIntegral_congr Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        max (z * cos t + c * sin t) 0 * sin t ^ (d - 1)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      exact mul_nonneg (le_max_right _ _)
        (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2) _)
  have step5 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-r ^ 2 / 2)) =
      ENNReal.ofReal (radialGammaIntegral d) := by
    rw [radialGammaIntegral, ofReal_integral_eq_lintegral_ofReal (integrableOn_radialGamma d)]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
      mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  have e0 : ∀ ρ ζ : ℝ, ρ ^ (d - 1) * max (z * ζ + ρ * c) 0 * Real.exp (-(ρ ^ 2 + ζ ^ 2) / 2) =
      G ζ ρ := fun ρ ζ ↦ rfl
  simp_rw [e0]
  rw [step1, ← lintegral_comp_polarCoord_symm, step3, step4, step5]

end B0121
