module

public import B0072.Statements.Main
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter B0072
open scoped ArithmeticFunction.zeta

namespace Statements

/-- R0388 Primitive Selberg class functions vanishing to at least twice the order of ζ at every
  non-trivial zero of ζ, sharpening R0153: for every integer n ≥ 2 and irrational λ with nλ > 3 and
  every sufficiently large integer Q there is a primitive Selberg class function P ≠ ζ with real
  coefficients, (s − 1)²P(s) entire of finite order and nonzero at s = 1, gamma factor Q^s Γ(λs)^n
  and root number 1 such that 2 ord_ρ ζ ≤ ord_ρ P ≤ 2 ord_ρ ζ + 1 at every non-trivial zero ρ of ζ,
  for some T₀ equality holds on the left whenever |Im ρ| ≥ T₀, for 0 < Re s < 1, ord_s P ≥ 2 if and
  only if ζ(s) = 0, every zero of P with 0 < Re s < 1 lies on Re s = 1/2, for Re s < 0, P(s) = 0 if
  and only if s = −j/λ for an integer j ≥ 1, and there is C such that for all real T the sum S(T) of
  ord_ρ P over the distinct zeros ρ of ζ with 0 < Im ρ ≤ T at which ord_ρ P ≥ 2 satisfies 2N(T) ≤
  S(T) ≤ 2N(T) + C, where N(T) is the number of zeros of ζ with 0 < Im ρ ≤ T counted with
  multiplicity, there is an integer K ≥ 0 with S(T) = 2N(T) + K for all sufficiently large T, and
  S(T) ≥ c T log T for every c < 1/π and all sufficiently large T -/
def PrimitiveFunctionsWithDoubleZetaDivisor : Prop :=
  ∀ (n : ℕ) (lam : ℝ), 2 ≤ n → Irrational lam → 3 < n * lam → ∀ᶠ Q : ℕ in atTop,
    ∃ (P : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ), IsPrimitive P ∧
      P ≠ (ζ : ArithmeticFunction ℂ) ∧ (∀ k, (P k).im = 0) ∧ HasFunctionalEquation P G 2 g ∧
      g 1 ≠ 0 ∧ G.r = n ∧ (∀ j, G.lambda j = lam ∧ G.mu j = 0) ∧ G.Q = Q ∧ G.omega = 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        2 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ ∧
          analyticOrderNatAt g ρ ≤ 2 * analyticOrderNatAt riemannZeta ρ + 1) ∧
      (∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T₀ ≤ |ρ.im| →
        analyticOrderNatAt g ρ = 2 * analyticOrderNatAt riemannZeta ρ) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → (2 ≤ analyticOrderNatAt g s ↔ riemannZeta s = 0)) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ j : ℕ, 0 < j ∧ s = ((-((j : ℝ) / lam) : ℝ) : ℂ))) ∧
      (∃ C : ℝ, ∀ T : ℝ,
        2 * (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
            (analyticOrderNatAt g ρ : ℝ) ∧
        ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
            (analyticOrderNatAt g ρ : ℝ) ≤
          2 * (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) + C) ∧
      (∃ K : ℕ, ∀ᶠ T in atTop,
        ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
            (analyticOrderNatAt g ρ : ℝ) =
          2 * (∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) + K) ∧
      ∀ c : ℝ, c < 1 / Real.pi → ∀ᶠ T in atTop, c * T * Real.log T ≤
        ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
          (analyticOrderNatAt g ρ : ℝ)

end Statements

end B0159
