module

public import B0055.Statements.Main
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace B0169.Statements

open Finset B0055.Statements

def SymmetrisedProductsBound (d : ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) →
    (∃ s ≤ r, PartitionRankLE (⇑T) s) →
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
    p.Prime → IsNonclassicalPoly (d + 1) P → (∃ s ≤ R, PartitionRankLE T s) →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ bound R ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x

/-- R0424 Linear bounds for decomposing symmetric multilinear forms on a common kernel: for every
  prime p and every finite-dimensional F_p-space V, R0116 holds with m + M ≤ r for d = 2, 3, m + M ≤
  4r for d = 4 and m + M ≤ 20491r for d = 5 in place of both bounds C(1 + r)^C, where m counts the
  linear forms -/
def LinearSymmetrisedProducts : Prop :=
  SymmetrisedProductsBound 2 (fun r => r) ∧ SymmetrisedProductsBound 3 (fun r => r) ∧
    SymmetrisedProductsBound 4 (fun r => 4 * r) ∧ SymmetrisedProductsBound 5 (fun r => 20491 * r)

/-- R0425 Non-classical polynomials of degree at most 5 whose top derivative has bounded partition
  rank have linearly bounded rank: there is C such that R0117 holds for every d ≤ 4 with CR + 1 in
  place of C(1 + R)^C -/
def LinearNonclassicalPolynomialRank : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, d ≤ 4 → RankBound d (fun R => C * R + 1)

/-- R0426 Linear decomposition bounds for symmetric multilinear forms imply linear rank bounds for
  non-classical polynomials: for all d, c ∈ ℕ, if R0116 holds at every order 6 ≤ e ≤ d + 1 for every
  prime p and every finite-dimensional F_p-space V with m + M ≤ c(r + 1) in place of both bounds C(1
  + r)^C, where m counts the linear forms, then for some C ∈ ℕ, R0117 holds for d with CR + 1 in
  place of C(1 + R)^C -/
def LinearRankOfLinearDecompositions : Prop :=
  ∀ d c : ℕ, (∀ e : ℕ, 6 ≤ e → e ≤ d + 1 → SymmetrisedProductsBound e (fun r => c * (r + 1))) →
    ∃ C : ℕ, RankBound d (fun R => C * R + 1)

/-- R0427 Explicit polynomial bounds for decomposing symmetric multilinear forms on a common kernel:
  R0116 holds with C = 2^(2·4^d) -/
def ExplicitSymmetrisedProducts : Prop :=
  ∀ d : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) →
    (∃ s ≤ r, PartitionRankLE (⇑T) s) →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      m ≤ 2 ^ (2 * 4 ^ d) * (1 + r) ^ 2 ^ (2 * 4 ^ d) ∧
      M ≤ 2 ^ (2 * 4 ^ d) * (1 + r) ^ 2 ^ (2 * 4 ^ d) ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

/-- R0428 Explicit dependence on d in the rank bound for non-classical polynomials: R0117 holds with
  C = 2^(24·4^d) -/
def ExplicitNonclassicalPolynomialRank : Prop :=
  ∀ d : ℕ, RankBound d (fun R => 2 ^ (24 * 4 ^ d) * (1 + R) ^ 2 ^ (24 * 4 ^ d))

end B0169.Statements
