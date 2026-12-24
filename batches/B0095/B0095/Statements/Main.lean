module

public import B0072.Statements.Main
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section

namespace B0095

open Complex Filter B0072
open scoped ArithmeticFunction.zeta

namespace Statements

/-- R0223 A primitive Selberg class function other than ζ whose multiple zeros at simple zeros of ζ
  up to height T are not o(T log T) in number: there is a primitive function P ≠ ζ of the Selberg
  class such that for every c < 1/(270π) and arbitrarily large T the number of simple zeros ρ of ζ
  with 0 < Im ρ ≤ T at which ord_ρ P ≥ 2 is at least c T log T -/
def MultipleZerosAtSimpleZetaZeros : Prop :=
  ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∀ c : ℝ, c < 1 / (270 * Real.pi) → ∃ᶠ T in atTop, c * T * Real.log T ≤
      ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
        analyticOrderNatAt riemannZeta ρ = 1 ∧ 2 ≤ analyticOrderNatAt g ρ}.ncard : ℝ)

end Statements

end B0095
