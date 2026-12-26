module

public import B0057.Statements.Main

@[expose] public section

namespace B0131

namespace Statements

open B0057 B0057.Statements
open scoped BigOperators ComplexConjugate

/-- R0321 The strong inverse conjecture for the Gowers U^{k+1} norm fails over F_p for every k ≥
  p + 3 with correlation and Gowers norm at least 1/p: for every prime p and every k ≥ p + 3 there
  is c > 0 such that for every M and every η > 0 there is n₀ such that for every n ≥ n₀ there are
  f : F_p^n → ℂ with |f| = 1, a non-classical polynomial P₀ : F_p^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P₀(x))| ≥ 1/p, so that ‖f‖_{U^{k+1}} ≥ 1/p, and a set H of at least (1 − η)·p^(nM)
  tuples h ∈ (F_p^n)^M such that for every h ∈ H, every m with 1 ≤ m ≤ M, every non-classical
  polynomial P : F_p^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and every
  F : ℂ^(F_p^M) → ℂ, E_x |e(P(x)) − F((f(x + a·h))_{a ∈ F_p^M})| ≥ c/m, where
  e(θ) = exp(2πiθ) and a·h = a_1h_1 + ⋯ + a_Mh_M -/
def StrongInverseFailsPrimeFieldInvPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

/-- R0322 The analogue over (Z/p²)^n of the strong inverse conjecture for the Gowers U^{k+1} norm
  fails for every k ≥ 2 with correlation and Gowers norm at least 1/p: for every prime p and every
  k ≥ 2 there is c > 0 such that for every M and every η > 0 there is n₀ such that for every n ≥ n₀
  there are f : (Z/p²)^n → ℂ with |f| = 1, a non-classical polynomial P₀ : (Z/p²)^n → ℝ/ℤ of degree
  at most k with |E_x f(x)·e(−P₀(x))| ≥ 1/p, so that ‖f‖_{U^{k+1}} ≥ 1/p, and a set H of at least
  (1 − η)·p^(2nM) tuples h ∈ ((Z/p²)^n)^M such that for every h ∈ H, every m with 1 ≤ m ≤ M, every
  non-classical polynomial P : (Z/p²)^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m
  and every F : ℂ^((Z/p²)^M) → ℂ, E_x |e(P(x)) − F((f(x + a·h))_{a ∈ (Z/p²)^M})| ≥ c/m, where
  e(θ) = exp(2πiθ) and a·h = a_1h_1 + ⋯ + a_Mh_M -/
def StrongInverseFailsPrimeSquareInvPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

end Statements

end B0131
