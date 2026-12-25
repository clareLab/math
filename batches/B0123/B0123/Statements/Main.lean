module

public import B0072.Basic

@[expose] public section

noncomputable section

namespace B0123

open B0072

def primeDiscrepancy (a b : ArithmeticFunction ℂ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, ‖a p - b p‖ / Real.sqrt p

namespace Statements

/-- R0297 Logarithmic lower bound for the prime discrepancy of Selberg class functions of
  different degrees: if a and b are in the Selberg class with functional equations whose gamma
  factors G and G′ satisfy deg G ≠ deg G′, and M(x) = Σ_{p ≤ x} |a(p) − b(p)|/√p satisfies
  M(x) ≤ C_ε x^ε for every ε > 0 and x ≥ 1, then there is C with
  M(x) ≥ log x/(128 max(deg G, deg G′)) − C for all x ≥ 1 -/
def DiscrepancyLowerBound : Prop :=
  ∀ (a b : ArithmeticFunction ℂ) (G G' : GammaFactor) (m m' : ℕ) (g h : ℂ → ℂ),
    SelbergClass a → SelbergClass b → HasFunctionalEquation a G m g →
    HasFunctionalEquation b G' m' h → G.degree ≠ G'.degree →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε) →
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      Real.log x / (128 * max G.degree G'.degree) - C ≤ primeDiscrepancy a b x

end Statements

end B0123
