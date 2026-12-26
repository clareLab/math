module

public import B0055.Statements.Main
public import B0057.Gowers.Cube
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0138.Statements

open Finset B0055.Statements
open scoped BigOperators

/-- R0334 Symmetric multilinear forms of bounded analytic rank over finite fields are combinations
  of concatenated symmetric powers of polynomially many lower-order forms: R0116 holds for every
  finite field K, every finite vector space V over K and every real s ≥ 0 with analytic rank at
  most s in place of partition rank at most r and C(1 + s)^C in place of C(1 + r)^C -/
def BiasSymmetrisedProducts : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] (χ : AddChar K ℂ) (s : ℝ) (T : (Fin d → V) →ₘₗ[K] K),
    χ ≠ 1 → 0 ≤ s → (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) →
    ((Fintype.card K : ℝ) ^ s)⁻¹ ≤ ‖𝔼 h, χ (T h)‖ →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      (m : ℝ) ≤ C * (1 + s) ^ C ∧ (M : ℝ) ≤ C * (1 + s) ^ C ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

/-- R0335 Non-classical polynomials of degree at most 4 in odd characteristic with large Gowers
  norm have linearly bounded rank: R0245 holds for d = 3, every odd prime p and every real r ≥ 0
  with C(1 + r) in place of C(1 + r)^C -/
def QuarticGowersRankBound : Prop :=
  ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (r : ℝ) (P : (Fin n → ZMod p) → UnitAddCircle),
    p ≠ 2 → 0 ≤ r → IsNonclassicalPoly 4 P →
    ((p : ℝ) ^ r)⁻¹ ≤ ‖B0057.gowersAvg 4 (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      (m : ℝ) ≤ C * (1 + r) ∧ (∀ i, IsNonclassicalPoly 3 (Q i)) ∧ ∀ x, P x = F fun i => Q i x

end B0138.Statements
