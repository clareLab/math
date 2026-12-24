module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

noncomputable section

namespace B0072

open Complex Filter
open scoped ComplexConjugate ArithmeticFunction.zeta

def FiniteOrder (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, ∀ s : ℂ, ‖g s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ d)

structure GammaFactor where
  Q : ℝ
  r : ℕ
  lambda : Fin r → ℝ
  mu : Fin r → ℂ
  omega : ℂ
  Q_pos : 0 < Q
  lambda_pos : ∀ j, 0 < lambda j
  mu_re_nonneg : ∀ j, 0 ≤ (mu j).re
  norm_omega : ‖omega‖ = 1

def GammaFactor.eval (G : GammaFactor) (s : ℂ) : ℂ :=
  (G.Q : ℂ) ^ s * ∏ j, Gamma (G.lambda j * s + G.mu j)

def HasFunctionalEquation (a : ArithmeticFunction ℂ) (G : GammaFactor) (m : ℕ)
    (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧ FiniteOrder g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m)) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      G.eval s * (g s / (s - 1) ^ m) =
        G.omega * conj (G.eval (1 - conj s) * (g (1 - conj s) / (1 - conj s - 1) ^ m))

def RamanujanBound (a : ArithmeticFunction ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ ε

def HasEulerProduct (a : ArithmeticFunction ℂ) : Prop :=
  ∃ (θ C : ℝ) (b : ℕ → ℕ → ℂ), θ < 1 / 2 ∧
    (∀ p j : ℕ, p.Prime → 0 < j → ‖b p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)) ∧
    ∀ s : ℂ, 1 < s.re →
      Summable (fun i : Nat.Primes × ℕ => b i.1 (i.2 + 1) * ((i.1 : ℂ) ^ (-s)) ^ (i.2 + 1)) ∧
        LSeries (fun n => a n) s =
          exp (∑' i : Nat.Primes × ℕ, b i.1 (i.2 + 1) * ((i.1 : ℂ) ^ (-s)) ^ (i.2 + 1))

def SelbergClass (a : ArithmeticFunction ℂ) : Prop :=
  a 1 = 1 ∧ RamanujanBound a ∧ HasEulerProduct a ∧
    ∃ (G : GammaFactor) (m : ℕ) (g : ℂ → ℂ), HasFunctionalEquation a G m g

def IsPrimitive (a : ArithmeticFunction ℂ) : Prop :=
  SelbergClass a ∧ a ≠ 1 ∧
    ∀ b c : ArithmeticFunction ℂ, SelbergClass b → SelbergClass c → a = b * c → b = 1 ∨ c = 1

namespace Statements

/-- R0152 A Selberg class function without the trivial zeros of ζ vanishing to at least 128 times
  the order of ζ at the non-trivial zeros of ζ: there is F in the Selberg class with (s − 1)^128
  F(s) entire of finite order, gamma factor Q^s Γ(s/√2)^128 for some Q > 0 and root number 1 such
  that ord_ρ F ≥ 128 ord_ρ ζ at every zero ρ of ζ with 0 < Re ρ < 1 and, for Re s < 0, F(s) = 0 if
  and only if s = −n√2 for an integer n ≥ 1 -/
def SelbergFunctionWithZetaZeros : Prop :=
  ∃ (F : ArithmeticFunction ℂ) (G : GammaFactor) (g : ℂ → ℂ), SelbergClass F ∧
    G.r = 128 ∧ (∀ j, G.lambda j = 1 / √2 ∧ G.mu j = 0) ∧ G.omega = 1 ∧
    HasFunctionalEquation F G 128 g ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt g ρ) ∧
    ∀ s : ℂ, s.re < 0 → (g s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ))

/-- R0153 A primitive Selberg class function other than ζ whose multiple zeros at zeros of ζ up to
  height T have total order not o(T log T): there are a primitive function P ≠ ζ of the Selberg
  class and c > 0 such that for arbitrarily large T the sum of ord_ρ P over the zeros ρ of ζ with 0
  < Im ρ ≤ T at which ord_ρ P ≥ 2 is at least c T log T -/
def MultipleZerosOfPrimitiveFunction : Prop :=
  ∃ (P : ArithmeticFunction ℂ) (m : ℕ) (g : ℂ → ℂ), IsPrimitive P ∧
    P ≠ (ζ : ArithmeticFunction ℂ) ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => P n) s (g s / (s - 1) ^ m)) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T in atTop, c * T * Real.log T ≤
      ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 2 ≤ analyticOrderNatAt g ρ),
        (analyticOrderNatAt g ρ : ℝ)

end Statements

end B0072
