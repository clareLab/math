module

public import B0121.Increment.SinePower
public import B0121.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace B0121

open Real

theorem sinPowIntegral_pi_add_two (n : ℕ) :
    sinPowIntegral (n + 2) π = (n + 1) / (n + 2) * sinPowIntegral n π := by
  rw [sinPowIntegral, integral_sin_pow, sin_zero, sin_pi]
  simp [sinPowIntegral]

theorem gammaRatio_add_two (n : ℕ) :
    √π * Gamma ((((n + 2 : ℕ) : ℝ) + 1) / 2) / Gamma ((((n + 2 : ℕ) : ℝ) + 2) / 2) =
      (n + 1) / (n + 2) * (√π * Gamma (((n : ℝ) + 1) / 2) / Gamma (((n : ℝ) + 2) / 2)) := by
  have e1 : (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have e2 : (((n + 2 : ℕ) : ℝ) + 2) / 2 = ((n : ℝ) + 2) / 2 + 1 := by push_cast; ring
  have h1 : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have h2 : 0 < ((n : ℝ) + 2) / 2 := by positivity
  rw [e1, e2, Gamma_add_one h1.ne', Gamma_add_one h2.ne']
  have hg : 0 < Gamma (((n : ℝ) + 2) / 2) := Gamma_pos_of_pos h2
  field_simp

theorem sinPowIntegral_pi_eq (d : ℕ) :
    sinPowIntegral d π = √π * Gamma (((d : ℝ) + 1) / 2) / Gamma (((d : ℝ) + 2) / 2) := by
  have key : ∀ n : ℕ, (sinPowIntegral n π =
      √π * Gamma (((n : ℝ) + 1) / 2) / Gamma (((n : ℝ) + 2) / 2)) ∧
      (sinPowIntegral (n + 1) π =
        √π * Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2) / Gamma ((((n + 1 : ℕ) : ℝ) + 2) / 2)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · have e : sinPowIntegral 0 π = π := by simp [sinPowIntegral]
        rw [e, show (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 by norm_num,
          show (((0 : ℕ) : ℝ) + 2) / 2 = 1 by norm_num, Gamma_one_half_eq, Real.Gamma_one,
          div_one, Real.mul_self_sqrt pi_pos.le]
      · have e : sinPowIntegral 1 π = 2 := by
          rw [sinPowIntegral_one, cos_pi]
          ring
        rw [e]
        have h32 : Gamma (3 / 2) = √π / 2 := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
            Gamma_one_half_eq]
          ring
        have := Real.sqrt_pos.2 pi_pos
        rw [show (((0 + 1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num,
          show (((0 + 1 : ℕ) : ℝ) + 2) / 2 = 3 / 2 by norm_num, Real.Gamma_one, h32]
        field_simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by omega, sinPowIntegral_pi_add_two, ih.1,
        gammaRatio_add_two]
  exact (key d).1

end B0121
