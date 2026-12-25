module

public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.Products
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import SelbergOrthogonality.OscillationGamma
public import SelbergOrthogonality.OscillationMeanSquare
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Selberg

theorem Upper.polynomial_secondMoment {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ}
    (h : Upper f k) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ T : ℝ, 2 ≤ T →
      normalizedSecondMoment f T ≤ C * T ^ b := by
  obtain ⟨D, hD, hbound⟩ := h
  refine ⟨Real.sqrt 2 * D * 2 ^ k, (k : ℝ), by positivity, by positivity, fun T hT => ?_⟩
  have hpos : 0 < T := by linarith
  have horder : -T ≤ T := by linarith
  have hnorm (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖f t‖ ≤ D * (2 * T) ^ k := by
    have hh := hbound t
    rw [Real.rpow_natCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [abs_le.mpr ht]) _) hD.le)
  have hupper : (∫ t in -T..T, ‖f t‖ ^ 2) ≤ 2 * T * (D * (2 * T) ^ k) ^ 2 := by
    have hh : (∫ t in -T..T, ‖f t‖ ^ 2) ≤ ∫ _t in -T..T, (D * (2 * T) ^ k) ^ 2 := by
      apply intervalIntegral.integral_mono_on horder
      · exact (hf.norm.pow _).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hnorm t ht) _
    simpa [intervalIntegral.integral_const, show T - -T = 2 * T by ring] using hh
  unfold normalizedSecondMoment
  calc
    _ ≤ Real.sqrt (T⁻¹ * (2 * T * (D * (2 * T) ^ k) ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hpos.le))
    _ = _ := by
      rw [show T⁻¹ * (2 * T * (D * (2 * T) ^ k) ^ 2) = 2 * (D * (2 * T) ^ k) ^ 2 by
        field_simp]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), mul_pow, rpow_natCast]
      ring

theorem Continuation.continuous_vertical {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun t => value m g (line σ t)) := by
  have hl : Continuous (line σ) := by unfold line; fun_prop
  unfold value
  apply (h.entire.continuous.comp hl).div ((hl.sub (continuous_const (y := (1 : ℂ)))).pow m)
  intro t
  apply pow_ne_zero m
  intro he
  apply hσ
  simpa using congrArg Complex.re (sub_eq_zero.mp he)

end Selberg
