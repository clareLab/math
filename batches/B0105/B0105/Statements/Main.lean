module

public import B0055.Statements.Main
public import B0057.Gowers.Cube
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0105

open Finset B0055.Statements B0057
open scoped BigOperators

namespace Statements

/-- R0245 Non-classical polynomials with large Gowers norm have polynomially bounded rank,
  uniformly in the characteristic: for every d there is C such that for every prime p, every n,
  every r and every non-classical polynomial P: F_p^n → ℝ/ℤ of degree at most d + 1 with
  ‖e(P)‖_{U^(d+1)}^(2^(d+1)) ≥ p^(−r), P is a function of at most C(1 + r)^C non-classical
  polynomials of degree at most d -/
def GowersNormRankBound : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
    IsNonclassicalPoly (d + 1) P →
    ((p : ℝ) ^ r)⁻¹ ≤ ‖gowersAvg (d + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * (1 + r) ^ C ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x

/-- R0246 Phases of non-classical polynomials with large Gowers norm correlate quasi-polynomially
  with phases of lower degree, uniformly in the characteristic: for every d there is C such that
  for every prime p, all s, n and r and every non-classical polynomial P: F_p^n → ℝ/ℤ of degree
  at most d with ‖e(P)‖_{U^(s+1)}^(2^(s+1)) ≥ p^(−r) there is a non-classical polynomial Q of degree
  at most s with |E_x e(P(x) − Q(x))| ≥ p^(−C(1 + r)^C) -/
def PolynomialPhaseInverse : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (s n r : ℕ)
    (P : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPoly d P →
    ((p : ℝ) ^ r)⁻¹ ≤ ‖gowersAvg (s + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
    ∃ Q : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly s Q ∧
      ((p : ℝ) ^ (C * (1 + r) ^ C))⁻¹ ≤ ‖𝔼 x, (AddCircle.toCircle (P x - Q x) : ℂ)‖

end Statements

end B0105
