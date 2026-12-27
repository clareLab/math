module

public import B0105.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0161.Statements

open Finset B0055.Statements B0057
open scoped BigOperators

/-- R0393 Exact expansion of scaled polynomial phases below the characteristic: for every prime p,
  all D, n ∈ ℕ with 1 ≤ D < p and every non-classical polynomial P: F_p^n → ℝ/ℤ of degree at most D,
  there are a finite set J with |J| = p^(nD) and non-classical polynomials R_j: F_p^n → ℝ/ℤ (j ∈ J)
  of degree at most D − 1 such that ‖e(P)‖_{U^D}^(2^D)·e(P(x)) = E_{j∈J} e(R_j(x)) for all x -/
def LowerDegreeExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
    1 ≤ D → D < p → IsNonclassicalPoly D P →
    ∃ (J : Type) (_ : Fintype J) (R : J → (Fin n → ZMod p) → UnitAddCircle),
      Fintype.card J = p ^ (n * D) ∧ (∀ j, IsNonclassicalPoly (D - 1) (R j)) ∧
      ∀ x, ((gowersNorm D (fun y => (AddCircle.toCircle (P y) : ℂ)) ^ 2 ^ D : ℝ) : ℂ) *
          (AddCircle.toCircle (P x) : ℂ) = 𝔼 j, (AddCircle.toCircle (R j x) : ℂ)

/-- R0394 Explicit power bounds for maximal phase correlation, sharpening R0246 for p > d: for every
  d ∈ ℕ, every prime p > d, all s, n ∈ ℕ with s < d and every non-classical polynomial P: F_p^n →
  ℝ/ℤ of degree at most d, put U = ‖e(P)‖_{U^(s+1)} and A(Q) = |E_x e(P(x) − Q(x))|. Every
  non-classical polynomial Q: F_p^n → ℝ/ℤ of degree at most s satisfies A(Q) ≤ U. Some such Q
  satisfies A(Q) ≥ U^(2^(s + 1 + 2d(d − s))). If s + 1 = d, some such Q satisfies A(Q) ≥ U^(2^d) -/
def PolynomialPhaseInversePower : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime] (s n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
    d < p → s < d → IsNonclassicalPoly d P →
    (∀ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q →
      ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖ ≤
        gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ))) ∧
    (∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
      gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) ^
          2 ^ (s + 1 + 2 * d * (d - s)) ≤
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖) ∧
    (s + 1 = d → ∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
      gowersNorm d (fun y => (AddCircle.toCircle (P y) : ℂ)) ^ 2 ^ d ≤
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖)

/-- R0395 A quasi-polynomial bound independent of p for the correlation in R0246: for every d ∈ ℕ
  there is a C ∈ ℕ such that for every prime p, all s, n ∈ ℕ, every non-classical polynomial P:
  F_p^n → ℝ/ℤ of degree at most d and every real δ > 0 with ‖e(P)‖_{U^(s+1)} ≥ δ, there is a
  non-classical polynomial Q: F_p^n → ℝ/ℤ of degree at most s with |E_x e(P(x) − Q(x))| ≥ exp(−C(1 +
  log(1/δ))^C) -/
def PolynomialPhaseInverseUniform : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (s n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (δ : ℝ), IsNonclassicalPoly d P → 0 < δ →
    δ ≤ gowersNorm (s + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) →
    ∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
      Real.exp (-((C : ℝ) * (1 + Real.log δ⁻¹) ^ C)) ≤
        ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖

end B0161.Statements
