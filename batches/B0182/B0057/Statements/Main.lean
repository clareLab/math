module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0057

open Finset
open scoped BigOperators ComplexConjugate

noncomputable def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f (x + ∑ i, if ω i then h i else 0))‖ ^ ((2 : ℝ) ^ s)⁻¹

namespace Statements

def cubeDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ} (P : V → G)
    (h : Fin k → V) (x : V) : G :=
  ∑ S : Finset (Fin k), ((-1 : ℤ) ^ (k - S.card)) • P (x + ∑ i ∈ S, h i)

def IsNonclassicalPoly {V G : Type*} [AddCommGroup V] [AddCommGroup G] (d : ℕ)
    (P : V → G) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), cubeDiff P h x = 0

/-- R0120 The strong inverse conjecture for the Gowers U^{k+1} norm fails over F_p for every
  k ≥ p + 3: for every prime p and every k ≥ p + 3 there is c > 0 such that for every M and every
  η > 0 there is n₀ such that for every n ≥ n₀ there are f : F_p^n → ℂ with |f| = 1 and
  ‖f‖_{U^{k+1}} ≥ p^(−3/2), a non-classical polynomial P₀ : F_p^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2) and a set H of at least (1 − η)·p^(nM) tuples h ∈ (F_p^n)^M such
  that for every h ∈ H, every m with 1 ≤ m ≤ M, every non-classical polynomial P : F_p^n → ℝ/ℤ of
  degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and every F : ℂ^(F_p^M) → ℂ,
  E_x |e(P(x)) − F((f(x + a·h))_{a ∈ F_p^M})| ≥ c/m, where e(θ) = exp(2πiθ) and
  a·h = a_1h_1 + ⋯ + a_Mh_M -/
def StrongInverseFailsPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

/-- R0121 The analogue over (Z/p²)^n of the strong inverse conjecture for the Gowers U^{k+1} norm
  fails for every k ≥ 2: for every prime p and every k ≥ 2 there is c > 0 such that for every M and
  every η > 0 there is n₀ such that for every n ≥ n₀ there are f : (Z/p²)^n → ℂ with |f| = 1 and
  ‖f‖_{U^{k+1}} ≥ p^(−3/2), a non-classical polynomial P₀ : (Z/p²)^n → ℝ/ℤ of degree at most k with
  |E_x f(x)·e(−P₀(x))| ≥ p^(−3/2) and a set H of at least (1 − η)·p^(2nM) tuples h ∈ ((Z/p²)^n)^M
  such that for every h ∈ H, every m with 1 ≤ m ≤ M, every non-classical polynomial
  P : (Z/p²)^n → ℝ/ℤ of degree at most k with |E_x f(x)·e(−P(x))| ≥ 1/m and every
  F : ℂ^((Z/p²)^M) → ℂ, E_x |e(P(x)) − F((f(x + a·h))_{a ∈ (Z/p²)^M})| ≥ c/m, where
  e(θ) = exp(2πiθ) and a·h = a_1h_1 + ⋯ + a_Mh_M -/
def StrongInverseFailsPrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

end Statements

end B0057
