module

public import B0031.Analytic.Strip
public import B0031.Analytic.Disc

@[expose] public section

namespace B0031

open Complex

noncomputable section

theorem phragmen_lindelof_bound (n : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (n * (Real.log 3 ^ 2 / 4) * z.re ^ 2))
    (hquarter : ∀ y : ℝ, ‖f (1 / 4 + y * I)‖ ≤ Real.exp (n * (1 / 1000) / 4))
    (haxis : ∀ t : ℝ, 15 ≤ Real.exp (-4 * Real.pi * t) → Real.exp (-4 * Real.pi * t) ≤ 65537 →
      ‖f (t * I)‖ ≤ Real.exp (-(n * (9 / 1000)))) :
    ‖f 0‖ ≤ Real.exp (-(n : ℝ) / 4000000) := by
  have h := disc_bound n f hf hgrowth
    (fun z h₀ h₁ => strip_bound n f hf hgrowth hquarter haxis z h₀ h₁)
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_left disc_exponent_ge hn]

end

end B0031
