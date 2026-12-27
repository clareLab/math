module

public import B0055.Statements.Main
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace B0169.FixedLength

open Finset B0055.Statements

def SymmetrisedProductsBound (d : ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) → PartitionRankLE (⇑T) r →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual (ZMod p) V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[ZMod p] ZMod p) (c : (Fin M → ℕ) → ZMod p),
      m + M ≤ bound r ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (IsClassical p T → ∀ i, IsClassical p (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

def RankBound (d : ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ (p n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin (d + 1) → Fin n → ZMod p) → ZMod p),
    p.Prime → IsNonclassicalPoly (d + 1) P → PartitionRankLE T R →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ bound R ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x

def LinearSymmetrisedProducts : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 5 → SymmetrisedProductsBound d (fun r => 20491 * r)

def LinearNonclassicalPolynomialRank : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, d ≤ 4 → RankBound d (fun R => C * R + 1)

def LinearRankOfLinearDecompositions : Prop :=
  ∀ d c : ℕ, (∀ e : ℕ, 2 ≤ e → e ≤ d + 1 → SymmetrisedProductsBound e (fun r => c * (r + 1))) →
    ∃ C : ℕ, RankBound d (fun R => C * R + 1)

def ExplicitSymmetrisedProducts : Prop :=
  ∀ d : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) → PartitionRankLE (⇑T) r →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      m ≤ 2 ^ (2 * 4 ^ d) * (1 + r) ^ 2 ^ (2 * 4 ^ d) ∧
      M ≤ 2 ^ (2 * 4 ^ d) * (1 + r) ^ 2 ^ (2 * 4 ^ d) ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

def ExplicitNonclassicalPolynomialRank : Prop :=
  ∀ d : ℕ, RankBound d (fun R => 2 ^ (24 * 4 ^ d) * (1 + R) ^ 2 ^ (24 * 4 ^ d))

end B0169.FixedLength
