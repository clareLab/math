module

public import Mathlib
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

def Euler (a : Coeff) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 ∧ 0 < C ∧ ∀ p : ℕ, p.Prime →
    ∃ b : ℕ → ℂ, b 1 = a p ∧
      (∀ j : ℕ, 0 < j → ‖b j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)) ∧
      ∀ z : ℂ, ‖z‖ < (p : ℝ)⁻¹ →
        ∃ l : ℂ, HasSum (fun j : ℕ => b (j+1) * z ^ (j+1)) l ∧
          HasSum (fun j : ℕ => a (p ^ j) * z ^ j) (Complex.exp l)

structure Member (a : Coeff) : Prop where
  mult : a.IsMultiplicative
  ramanujan : Ramanujan a
  euler : Euler a
  analytic : ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g

def Primitive (a : Coeff) : Prop :=
  Member a ∧ a ≠ 1 ∧ ∀ b c : Coeff, Member b → Member c → a = b * c → b = 1 ∨ c = 1

end Selberg
