module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

namespace B0136.Statements

/-- R0332 Integral representations of the elementary abelian group of order 8: let G = (ℤ/2ℤ)³; for
  every r the ℤ[G]-lattices of rank r fall into at most 8^(r + 3r(r − 1)/2) isomorphism classes, and
  for every n ≥ 1 there are at least 2^(8n² − 28n) pairwise non-isomorphic ℤ[G]-lattices M that are
  free over ℤ[H] for every subgroup H of order 2 and satisfy M ⊗ ℚ ≅ ℚ[G]^n -/
def IntegralRepresentationsOfElementaryAbelianGroup : Prop :=
  (∀ (r K : ℕ) (ρ : Fin K → Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (Fin r → ℤ)),
    (∀ i j, (∃ e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ), ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j) →
    K ≤ 8 ^ (r + 3 * (r * (r - 1) / 2))) ∧
  ∀ n : ℕ, 1 ≤ n → ∃ (K : ℕ)
    (ρ : Fin K → Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (Fin (8 * n) → ℤ)),
    (2 : ℝ) ^ (8 * (n : ℤ) ^ 2 - 28 * n) ≤ K ∧
    (∀ i g, g ≠ 1 → ∃ (b : Module.Basis (Fin (8 * n)) ℤ (Fin (8 * n) → ℤ))
      (σ : Equiv.Perm (Fin (8 * n))), (∀ k, σ k ≠ k) ∧ ∀ k, ρ i g (b k) = b (σ k)) ∧
    (∀ i (χ : Multiplicative (Fin 3 → ZMod 2) →* ℤˣ),
      Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ i g) (χ g : ℤ)) = n) ∧
    ∀ i j, (∃ e : (Fin (8 * n) → ℤ) ≃ₗ[ℤ] (Fin (8 * n) → ℤ),
      ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j

end B0136.Statements
