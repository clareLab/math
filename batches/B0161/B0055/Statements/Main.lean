module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace B0055.Statements

open Finset

noncomputable def blockVal {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d k : ℕ}
    (S : (Fin k → V) →ₘₗ[K] K) (B : Finset (Fin d)) (h : Fin d → V) : K :=
  if hB : B.card = k then S fun j => h (B.orderEmbOfFin hB j) else 0

noncomputable def symProd {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d M : ℕ}
    {k : Fin M → ℕ} (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (μ : Fin M → ℕ)
    (h : Fin d → V) : K :=
  ∑ P : Finpartition (univ : Finset (Fin d)), ∑ l : P.parts → Fin M,
    if ∀ i, (univ.filter fun B => l B = i).card = μ i then ∏ B, blockVal (S (l B)) B.1 h
    else 0

def PartitionRankLE {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (T : (Fin d → V) → K) (r : ℕ) : Prop :=
  ∃ (A : Fin r → Finset (Fin d)) (a : (j : Fin r) → (A j → V) →ₘₗ[K] K)
    (b : (j : Fin r) → (((A j)ᶜ : Finset (Fin d)) → V) →ₘₗ[K] K),
    (∀ j, (A j).Nonempty ∧ (A j)ᶜ.Nonempty) ∧
      ∀ h, T h = ∑ j, a j (fun i => h i) * b j (fun i => h i)

def IsClassical {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ} (p : ℕ)
    (T : (Fin d → V) →ₘₗ[K] K) : Prop :=
  ∀ (A : Finset (Fin d)) (h : Fin d → V), A.card = p → (∀ i ∈ A, ∀ j ∈ A, h i = h j) →
    T h = 0

/-- R0116 Symmetric multilinear forms of bounded partition rank are combinations of concatenated
  symmetric powers of polynomially many lower-order forms: for every d there is C such that for
  every field K, every vector space V over K, every r and every symmetric d-linear form
  T: V^d → K of partition rank at most r there are at most C(1 + r)^C linear forms on V and
  M ≤ C(1 + r)^C symmetric multilinear forms S_1, …, S_M on V of orders between 2 and d − 1,
  classical if K has positive characteristic and T is classical, such that on the common kernel
  of the linear forms T is a linear combination of the concatenations
  Sym^{μ_1}(S_1) ∗ ⋯ ∗ Sym^{μ_M}(S_M), where Sym^0(S_i) = 1 -/
def SymmetrisedProducts : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (T : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) → PartitionRankLE (⇑T) r →
    ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual K V) (k : Fin M → ℕ)
      (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[K] K) (c : (Fin M → ℕ) → K),
      m ≤ C * (1 + r) ^ C ∧ M ≤ C * (1 + r) ^ C ∧
      (∀ i, 2 ≤ k i ∧ k i < d ∧
        ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
      (ringChar K ≠ 0 → IsClassical (ringChar K) T → ∀ i, IsClassical (ringChar K) (S i)) ∧
      ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
        T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

noncomputable def toCircle (p : ℕ) (a : ZMod p) : UnitAddCircle :=
  (((a.val : ℝ) / p : ℝ) : UnitAddCircle)

def cubeDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ} (P : V → G)
    (h : Fin k → V) (x : V) : G :=
  ∑ S : Finset (Fin k), ((-1 : ℤ) ^ (k - S.card)) • P (x + ∑ i ∈ S, h i)

def IsNonclassicalPoly {V G : Type*} [AddCommGroup V] [AddCommGroup G] (d : ℕ)
    (P : V → G) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), cubeDiff P h x = 0

/-- R0117 Non-classical polynomials whose top derivative has bounded partition rank have
  polynomially bounded rank: for every d there is C such that for every prime p, every n, every R
  and every non-classical polynomial P: F_p^n → ℝ/ℤ of degree at most d + 1 with
  Δ_{h_1} ⋯ Δ_{h_{d+1}} P(x) = T(h_1, …, h_{d+1})/p for all h_1, …, h_{d+1}, x and a map
  T: (F_p^n)^{d+1} → F_p of partition rank at most R, P is a function of at most C(1 + R)^C
  non-classical polynomials of degree at most d -/
def NonclassicalPolynomialRank : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (p n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
    (T : (Fin (d + 1) → Fin n → ZMod p) → ZMod p),
    p.Prime → IsNonclassicalPoly (d + 1) P → PartitionRankLE T R →
    (∀ h x, cubeDiff P h x = toCircle p (T h)) →
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ C * (1 + R) ^ C ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x

end B0055.Statements
