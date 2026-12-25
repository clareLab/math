module

public import B0116.Expansion.Fourier
public import B0116.Expansion.Cones
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_stdAddChar_sub_one_sq_le (a : ZMod p) :
    ‖(ZMod.stdAddChar a : ℂ) - 1‖ ^ 2 ≤ 4 := by
  have h : ‖(ZMod.stdAddChar a : ℂ) - 1‖ ≤ 2 := by
    calc ‖(ZMod.stdAddChar a : ℂ) - 1‖ ≤ ‖(ZMod.stdAddChar a : ℂ)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by
          rw [AddChar.norm_apply, norm_one]
          norm_num
  nlinarith [norm_nonneg ((ZMod.stdAddChar a : ℂ) - 1)]

theorem two_le_norm_stdAddChar_sub_one_sq (a : ZMod p)
    (h : ¬ (-(p : ℤ) < 4 * a.valMinAbs ∧ 4 * a.valMinAbs < p)) :
    2 ≤ ‖(ZMod.stdAddChar a : ℂ) - 1‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hra : ((a.valMinAbs : ℤ) : ZMod p) = a := ZMod.coe_valMinAbs a
  have hb : a.valMinAbs.natAbs ≤ p / 2 := ZMod.natAbs_valMinAbs_le a
  have h4 : (p : ℝ) ≤ 4 * |(a.valMinAbs : ℝ)| := by
    have : (p : ℤ) ≤ 4 * |a.valMinAbs| := by
      rcases le_or_gt 0 a.valMinAbs with h0 | h0
      · rw [abs_of_nonneg h0]
        omega
      · rw [abs_of_neg h0]
        omega
    exact_mod_cast this
  have h2 : 2 * |(a.valMinAbs : ℝ)| ≤ p := by
    have : 2 * |a.valMinAbs| ≤ (p : ℤ) := by
      rw [Int.abs_eq_natAbs]
      omega
    exact_mod_cast this
  have e1 : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * a.valMinAbs / p : ℝ) : ℂ)) := by
    conv_lhs => rw [← hra]
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sin_sq_eq_half_sub]
  have hc : Real.cos (2 * (2 * Real.pi * a.valMinAbs / p / 2)) ≤ 0 := by
    rw [show 2 * (2 * Real.pi * a.valMinAbs / p / 2) = 2 * Real.pi * a.valMinAbs / p by ring,
      ← Real.cos_abs, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two,
      abs_of_pos hp]
    have hpi := Real.pi_pos
    have k1 := mul_le_mul_of_nonneg_left h4 hpi.le
    have k2 := mul_le_mul_of_nonneg_left h2 hpi.le
    have k3 : 0 < Real.pi * p := mul_pos hpi hp
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ hp]
      linarith
    · rw [div_le_iff₀ hp]
      linarith
  linarith

variable {G : Type*} [Group G] [Fintype G]

theorem displacement_column_sq_le (n : ZMod p × ZMod p → G)
    (hn : ∀ x y, n (x + y) = n x * n y) (a b : G)
    (ha : ∀ x, n (horizontalShear x) * a = a * n x)
    (hb : ∀ x, n (verticalShear x) * b = b * n x) (φ : G → ℂ) (y : ZMod p × ZMod p) :
    displacement (n y) φ ^ 2 ≤
      18 * (displacement (n (1, 0)) φ ^ 2 + displacement (n (0, 1)) φ ^ 2) +
        40 * l2Norm φ * (displacement a φ + displacement b φ) := by
  classical
  have hμ0 : ∀ ξ, 0 ≤ spectralMass n φ ξ := spectralMass_nonneg n φ
  have hpa : ∀ ξ x : ZMod p × ZMod p,
      pairing ξ (horizontalShear x) = pairing (verticalShear ξ) x := by
    intro ξ x
    simp only [pairing, horizontalShear, verticalShear, Equiv.coe_fn_mk]
    ring
  have hpb : ∀ ξ x : ZMod p × ZMod p,
      pairing ξ (verticalShear x) = pairing (horizontalShear ξ) x := by
    intro ξ x
    simp only [pairing, horizontalShear, verticalShear, Equiv.coe_fn_mk]
    ring
  have hcmp : ∀ u : G, ∑ ξ, |spectralMass n (rightTranslate u φ) ξ - spectralMass n φ ξ| ≤
      2 * l2Norm φ * displacement u φ := by
    intro u
    have h := sum_abs_spectralMass_sub_le n φ (rightTranslate u φ)
    rw [l2Norm_rightTranslate] at h
    have e : √(2 * (l2Norm φ ^ 2 + l2Norm φ ^ 2)) = 2 * l2Norm φ := by
      rw [show 2 * (l2Norm φ ^ 2 + l2Norm φ ^ 2) = (2 * l2Norm φ) ^ 2 by ring,
        Real.sqrt_sq (by have := l2Norm_nonneg φ; positivity)]
    rw [e] at h
    calc _ ≤ _ := h
      _ = 2 * l2Norm φ * displacement u φ := by
          rw [displacement]
          ring
  have h1 : ∑ ξ, |spectralMass n φ (verticalShear ξ) - spectralMass n φ ξ| ≤
      2 * l2Norm φ * displacement a φ := by
    have := hcmp a
    simp only [spectralMass_rightTranslate_of_conj n a horizontalShear verticalShear ha hpa]
      at this
    exact this
  have h2 : ∑ ξ, |spectralMass n φ (horizontalShear ξ) - spectralMass n φ ξ| ≤
      2 * l2Norm φ * displacement b φ := by
    have := hcmp b
    simp only [spectralMass_rightTranslate_of_conj n b verticalShear horizontalShear hb hpb]
      at this
    exact this
  have hcone := weight_ne_zero_le (spectralMass n φ) hμ0 _ _ h1 h2
  have hy : displacement (n y) φ ^ 2 ≤ 4 * weight (spectralMass n φ) (fun ξ => ξ ≠ 0) := by
    rw [displacement_sq_eq_sum n hn, weight, mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    by_cases hξ : ξ = 0
    · rw [ite_eq_right (not_not.2 hξ), hξ]
      simp [pairing]
    · rw [ite_eq_left hξ]
      exact mul_le_mul_of_nonneg_right (norm_stdAddChar_sub_one_sq_le _) (hμ0 ξ)
  have ht : 2 * weight (spectralMass n φ) (fun ξ => ¬ InSquare ξ) ≤
      displacement (n (1, 0)) φ ^ 2 + displacement (n (0, 1)) φ ^ 2 := by
    rw [displacement_sq_eq_sum n hn, displacement_sq_eq_sum n hn, weight, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    have hp1 : pairing ξ (1, 0) = ξ.1 := by simp [pairing]
    have hp2 : pairing ξ (0, 1) = ξ.2 := by simp [pairing]
    rw [hp1, hp2]
    have n1 : 0 ≤ ‖(ZMod.stdAddChar ξ.1 : ℂ) - 1‖ ^ 2 := by positivity
    have n2 : 0 ≤ ‖(ZMod.stdAddChar ξ.2 : ℂ) - 1‖ ^ 2 := by positivity
    have m0 := hμ0 ξ
    by_cases hs : InSquare ξ
    · rw [ite_eq_right (not_not.2 hs), mul_zero]
      positivity
    · rw [ite_eq_left hs]
      have key : 2 ≤ ‖(ZMod.stdAddChar ξ.1 : ℂ) - 1‖ ^ 2 +
          ‖(ZMod.stdAddChar ξ.2 : ℂ) - 1‖ ^ 2 := by
        by_cases h1' : -(p : ℤ) < 4 * ξ.1.valMinAbs ∧ 4 * ξ.1.valMinAbs < p
        · have := two_le_norm_stdAddChar_sub_one_sq ξ.2
            (fun h2' => hs ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩)
          linarith
        · have := two_le_norm_stdAddChar_sub_one_sq ξ.1 h1'
          linarith
      nlinarith
  linarith

end

end B0116
