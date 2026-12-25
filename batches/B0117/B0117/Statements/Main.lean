module

public import B0055.Statements.Main
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

namespace B0117.Statements

open Finset B0055.Statements

def lastPos (m : ℕ) : Fin (2 * m + 2) := ⟨2 * m + 1, by omega⟩

def penultPos (m : ℕ) : Fin (2 * m + 2) := ⟨2 * m, by omega⟩

noncomputable def twoBlock {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {m : ℕ}
    (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (h : Fin (2 * m + 2) → V) : K :=
  ∑ J ∈ (univ.powersetCard (m + 1)).filter (fun J => penultPos m ∈ J ∧ lastPos m ∉ J),
    blockVal σ J h * blockVal σ Jᶜ h

/-- R0278 Approximately symmetric multilinear forms are close to symmetric ones except in even order
  at least 4 and characteristic 2: for every d there is C such that for every field K, every vector
  space V over K, every set A of variables, every d-linear form α and every r, if A has fewer than d
  elements, or an odd number of elements, or exactly two, or K does not have characteristic 2, and
  α − α∘π has partition rank at most r for every permutation π of the variables fixing every
  variable outside A, then there is a d-linear form α′ with α′∘π = α′ for all these π and α − α′ of
  partition rank at most C(1 + r)^C -/
def ApproximateSymmetrisation : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (A : Finset (Fin d)) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
    (A.card < d ∨ Odd A.card ∨ A.card = 2 ∨ ringChar K ≠ 2) →
    (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) →
      PartitionRankLE (fun h => α h - α (h ∘ π)) r) →
    ∃ α' : (Fin d → V) →ₘₗ[K] K,
      (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) → ∀ h, α' (h ∘ π) = α' h) ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C)

/-- R0279 Approximately symmetric multilinear forms of every even order at least 4 over F_2 can be
  far from symmetric ones: for every even k ≥ 4 there is C such that for every n there is a k-linear
  form T on F_2^n with T − T∘π of partition rank at most binom(k − 2, k/2 − 1) for every
  permutation π, and n ≤ C(1 + D)^C whenever T − S has partition rank at most D for a symmetric
  k-linear form S -/
def EvenOrderCounterexamples : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∃ C : ℕ, ∀ n : ℕ,
    ∃ T : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2,
      (∀ π : Equiv.Perm (Fin k),
        PartitionRankLE (fun h => T h - T (h ∘ π)) ((k - 2).choose (k / 2 - 1))) ∧
      ∀ (S : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2) (D : ℕ),
        (∀ (π : Equiv.Perm (Fin k)) h, S (h ∘ π) = S h) →
        PartitionRankLE (fun h => T h - S h) D → n ≤ C * (1 + D) ^ C

/-- R0280 Two-block obstruction to symmetrising multilinear forms in characteristic 2: for every
  m ≥ 1 there is C such that for every field K of characteristic 2, every vector space V over K,
  every (2m + 2)-linear form α symmetric in its first 2m + 1 variables and every r with α + α∘τ
  of partition rank at most r, where τ exchanges the last two variables and
  TB_σ(x) = Σ σ(x_J)σ(x_{J^c}) over the sets J of m + 1 variables containing the (2m + 1)st and
  not the last, each read in increasing order: there are n ≤ C(1 + r)^C symmetric
  (m + 1)-linear forms w_i, scalars c_i and a (2m + 2)-linear form β symmetric in its first
  2m + 1 variables of partition rank at most C(1 + r)^C with α + α∘τ = Σ_i c_i TB_{w_i} + β + β∘τ;
  if K is perfect, there are such a β and a symmetric (m + 1)-linear form σ with
  α + α∘τ = TB_σ + β + β∘τ; and for every symmetric (m + 1)-linear form σ and every
  (2m + 2)-linear form β symmetric in its first 2m + 1 variables of partition rank at most b with
  α + α∘τ = TB_σ + β + β∘τ, if σ has partition rank at most s then α − S has partition rank at
  most C(1 + b + s)^C for some symmetric form S, and if α − S has partition rank at most D for a
  symmetric form S then σ has partition rank at most C(1 + b + D)^C -/
def TwoBlockObstruction : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ (K V : Type) [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    (α : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (r : ℕ),
    (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, α (h ∘ π) = α h) →
    PartitionRankLE (fun h => α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m))) r →
    (∃ (n : ℕ) (c : Fin n → K) (w : Fin n → (Fin (m + 1) → V) →ₘₗ[K] K)
        (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K),
      n ≤ C * (1 + r) ^ C ∧ (∀ i (π : Equiv.Perm (Fin (m + 1))) h, w i (h ∘ π) = w i h) ∧
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, β (h ∘ π) = β h) ∧
      PartitionRankLE (⇑β) (C * (1 + r) ^ C) ∧
      ∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
        ∑ i, c i * twoBlock (w i) h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) ∧
    (PerfectRing K 2 → ∃ (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K),
      (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) ∧
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, β (h ∘ π) = β h) ∧
      PartitionRankLE (⇑β) (C * (1 + r) ^ C) ∧
      ∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
        twoBlock σ h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) ∧
    ∀ (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (β : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (b : ℕ),
      (∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) →
      (∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m → ∀ h, β (h ∘ π) = β h) →
      PartitionRankLE (⇑β) b →
      (∀ h, α h + α (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
        twoBlock σ h + β h + β (h ∘ Equiv.swap (penultPos m) (lastPos m))) →
      (∀ s, PartitionRankLE (⇑σ) s → ∃ S : (Fin (2 * m + 2) → V) →ₘₗ[K] K,
        (∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, S (h ∘ π) = S h) ∧
        PartitionRankLE (fun h => α h - S h) (C * (1 + b + s) ^ C)) ∧
      ∀ (S : (Fin (2 * m + 2) → V) →ₘₗ[K] K) (D : ℕ),
        (∀ (π : Equiv.Perm (Fin (2 * m + 2))) h, S (h ∘ π) = S h) →
        PartitionRankLE (fun h => α h - S h) D → PartitionRankLE (⇑σ) (C * (1 + b + D) ^ C)

end B0117.Statements
