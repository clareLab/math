module

public import B0121.Increment.SinePower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace B0121

open Real Set intervalIntegral

theorem hasDerivAt_sin_pow_div (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    HasDerivAt (fun t ↦ sin t ^ d / d) (sin t ^ (d - 1) * cos t) t := by
  have h := ((hasDerivAt_sin t).pow d).div_const (d : ℝ)
  convert h using 1
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp

theorem integral_max_of_sign (d : ℕ) (hd : 1 ≤ d) {z c θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π)
    (hpos : ∀ t ∈ Icc 0 θ, 0 ≤ z * cos t + c * sin t)
    (hneg : ∀ t ∈ Icc θ π, z * cos t + c * sin t ≤ 0) :
    ∫ t in (0 : ℝ)..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) =
      z * (sin θ ^ d / d) + c * sinPowIntegral d θ := by
  have hcont : Continuous fun t ↦ max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) := by
    fun_prop
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 θ)
    (hcont.intervalIntegrable θ π)]
  have e1 : ∫ t in (0 : ℝ)..θ, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) =
      ∫ t in (0 : ℝ)..θ, (z * (sin t ^ (d - 1) * cos t) + c * sin t ^ d) := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le h0] at ht
    have e : sin t ^ d = sin t ^ (d - 1) * sin t := by rw [← pow_succ, Nat.sub_add_cancel hd]
    simp only [max_eq_left (hpos t ht), e]
    ring
  have e2 : ∫ t in θ..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) = 0 := by
    rw [integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
    intro t ht
    rw [uIcc_of_le h1] at ht
    simp only [max_eq_right (hneg t ht), zero_mul]
  have hc1 : Continuous fun t ↦ z * (sin t ^ (d - 1) * cos t) := by fun_prop
  have hc2 : Continuous fun t ↦ c * sin t ^ d := by fun_prop
  rw [e1, e2, add_zero, integral_add (hc1.intervalIntegrable 0 θ) (hc2.intervalIntegrable 0 θ),
    integral_const_mul, integral_const_mul,
    integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_sin_pow_div d hd t)
      ((by fun_prop : Continuous fun t ↦ sin t ^ (d - 1) * cos t).intervalIntegrable 0 θ)]
  rw [sin_zero, zero_pow (show d ≠ 0 by omega), zero_div, sub_zero]
  rfl

theorem integral_max_cos_sin (d : ℕ) (hd : 1 ≤ d) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    ∃ θ ∈ Icc 0 π, ∫ t in (0 : ℝ)..π, max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) =
      z * (sin θ ^ d / d) + c * sinPowIntegral d θ := by
  rcases hz.eq_or_lt with hz0 | hz0
  · subst hz0
    rcases le_or_gt c 0 with hc | hc
    · refine ⟨0, ⟨le_rfl, pi_pos.le⟩, integral_max_of_sign d hd le_rfl pi_pos.le ?_ ?_⟩
      · intro t ht
        have e : t = 0 := le_antisymm ht.2 ht.1
        simp [e]
      · intro t ht
        have := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
        nlinarith
    · refine ⟨π, ⟨pi_pos.le, le_rfl⟩, integral_max_of_sign d hd pi_pos.le le_rfl ?_ ?_⟩
      · intro t ht
        have := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
        nlinarith
      · intro t ht
        have e : t = π := le_antisymm ht.2 ht.1
        simp [e]
  · set α := arctan (c / z)
    have hcos : 0 < cos α := cos_arctan_pos _
    have hsin : sin α = c / z * cos α := by
      rw [sin_arctan, cos_arctan]
      ring
    have hz' := hz0.ne'
    have hc' := hcos.ne'
    have key : ∀ t, z * cos t + c * sin t = z / cos α * cos (t - α) := by
      intro t
      rw [cos_sub, hsin]
      field_simp
    have hα1 := arctan_lt_pi_div_two (c / z)
    have hα2 := neg_pi_div_two_lt_arctan (c / z)
    refine ⟨α + π / 2, ⟨by linarith, by linarith⟩,
      integral_max_of_sign d hd (by linarith) (by linarith) ?_ ?_⟩
    · intro t ht
      rw [key]
      exact mul_nonneg (div_nonneg hz hcos.le)
        (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
    · intro t ht
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hz hcos.le)
        (cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))

end B0121
