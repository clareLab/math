module

public import B0114.Statements.Main
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0114

theorem quadratic_lt_two_pow (h : ℕ) (hh : 8 ≤ h) : (249 / 100 : ℝ) * (h + 1) ^ 2 < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    have e : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [e]
    nlinarith [ih, hk', sq_nonneg (k : ℝ)]

theorem innerProductBelowTheta :
    ∀ h : ℕ, 8 ≤ h →
      (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ < 4 / (1 + 2 ^ (-(h : ℝ) / 2)) := by
  intro h hh
  have hh' : (8 : ℝ) ≤ h := by exact_mod_cast hh
  set t : ℝ := (2 : ℝ) ^ ((h : ℝ) / 2) with ht
  have tpos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hu : (2 : ℝ) ^ (-(h : ℝ) / 2) = t⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have ht2 : t ^ 2 = 2 ^ h := by
    rw [ht, ← Real.rpow_mul_natCast (by norm_num),
      show (h : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((h : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hp := quadratic_lt_two_pow h hh
  have hpi := Real.pi_lt_d2
  have key : Real.pi * (h + 1) < 2 * t := by
    have h1 : (315 / 100 * ((h : ℝ) + 1)) ^ 2 < (2 * t) ^ 2 := by nlinarith [ht2]
    have h2 : 315 / 100 * ((h : ℝ) + 1) < 2 * t := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul hc hc (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  rw [hu]
  have hx0 : (0 : ℝ) < 1 / (h + 1) := by positivity
  have hx1 : 1 / ((h : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hasin : 1 / ((h : ℝ) + 1) ≤ Real.arcsin (1 / (h + 1)) := by
    have := Real.sin_le (Real.arcsin_nonneg.mpr hx0.le)
    rwa [Real.sin_arcsin (by linarith) hx1] at this
  have hB : 0 < (1 + t⁻¹) / 4 := by positivity
  have hlt : t⁻¹ / 4 < 1 / ((h : ℝ) + 1) / (2 * Real.pi) := by
    have e1 : t⁻¹ / 4 = 1 / (4 * t) := by ring
    have e2 : 1 / ((h : ℝ) + 1) / (2 * Real.pi) = 1 / (2 * Real.pi * (h + 1)) := by
      rw [div_div, mul_comm ((h : ℝ) + 1)]
    rw [e1, e2]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hle : 1 / ((h : ℝ) + 1) / (2 * Real.pi) ≤ Real.arcsin (1 / (h + 1)) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hasin (by positivity)
  have hA : (1 + t⁻¹) / 4 < 1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi) := by linarith
  calc (1 / 4 + Real.arcsin (1 / (h + 1)) / (2 * Real.pi))⁻¹ < ((1 + t⁻¹) / 4)⁻¹ :=
        (inv_lt_inv₀ (hB.trans hA) hB).mpr hA
    _ = 4 / (1 + t⁻¹) := inv_div _ _

end B0114
