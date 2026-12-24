module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0090

open Module

def compress {K : Type*} [Field K] {M : Type*} [Fintype M] {p₁ p₂ p₃ : ℕ} (σ : Fin p₁ → M)
    (B : Matrix (Fin p₂) M ℤ) (C : Matrix (Fin p₃) M ℤ) :
    (M → M → M → K) →ₗ[K] (Fin p₁ → Fin p₂ → Fin p₃ → K) where
  toFun x i j k := ∑ u, ∑ v, (B j u : K) * (C k v : K) * x (σ i) u v
  map_add' x y := by
    funext i j k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i j k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

def tensorMap {K : Type*} [Field K] {M : Type*} [Fintype M] {p₁ p₂ p₃ : ℕ}
    (A : Matrix (Fin p₁) M K) (B : Matrix (Fin p₂) M K) (C : Matrix (Fin p₃) M K) :
    (M → M → M → K) →ₗ[K] (Fin p₁ → Fin p₂ → Fin p₃ → K) where
  toFun x i j k := ∑ u, ∑ v, ∑ w, A i u * B j v * C k w * x u v w
  map_add' x y := by
    funext i j k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i j k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by ring

namespace Statements

/-- R0207 Subspaces of q × q × q arrays of dimension at least (p₁ + p₂ + p₃ − 1)q² − q compress
  onto all p₁ × p₂ × p₃ arrays: for every field K of characteristic zero, every nonempty finite set
  M with q elements, all natural numbers p₁, p₂, p₃ with p₂, p₃ ≥ 1 and every subspace U of
  K^(M×M×M) with (p₁ + p₂ + p₃ − 1)q² ≤ dim U + q, there are an injective map
  σ : {0, …, p₁ − 1} → M and integer matrices B of size p₂ × M and C of size p₃ × M such that the
  map x ↦ (Σ_{u,v ∈ M} B(j,u) C(k,v) x(σ(i),u,v))_{i,j,k} maps U onto K^(p₁×p₂×p₃) -/
def ArrayCompression : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (M : Type) [Fintype M] [Nonempty M] (p₁ p₂ p₃ : ℕ)
    (U : Submodule K (M → M → M → K)), 1 ≤ p₂ → 1 ≤ p₃ →
    (p₁ + p₂ + p₃ - 1) * Fintype.card M ^ 2 ≤ finrank K U + Fintype.card M →
    ∃ (σ : Fin p₁ → M) (B : Matrix (Fin p₂) M ℤ) (C : Matrix (Fin p₃) M ℤ),
      Function.Injective σ ∧ Function.Surjective ((compress (K := K) σ B C).comp U.subtype)

/-- R0208 A subspace of q × q × q arrays of dimension q³ − (q + 1 − p₁)(q + 1 − p₂)(q + 1 − p₃)
  that no A ⊗ B ⊗ C maps onto all p₁ × p₂ × p₃ arrays: for every field K and all natural numbers
  p₁, p₂, p₃, q with 1 ≤ p₁, p₂, p₃ ≤ q + 1, the subspace U of arrays x : {0, …, q − 1}³ → K with
  x(u,v,w) = 0 whenever u ≥ p₁ − 1, v ≥ p₂ − 1 and w ≥ p₃ − 1 has dimension
  q³ − (q + 1 − p₁)(q + 1 − p₂)(q + 1 − p₃), and no map
  x ↦ (Σ_{u,v,w} A(i,u) B(j,v) C(k,w) x(u,v,w))_{i,j,k} with matrices A, B, C over K of sizes
  p₁ × q, p₂ × q, p₃ × q maps U onto K^(p₁×p₂×p₃) -/
def ArrayCompressionLowerBound : Prop :=
  ∀ (K : Type) [Field K] (p₁ p₂ p₃ q : ℕ), 1 ≤ p₁ → 1 ≤ p₂ → 1 ≤ p₃ →
    p₁ ≤ q + 1 → p₂ ≤ q + 1 → p₃ ≤ q + 1 →
    ∃ U : Submodule K (Fin q → Fin q → Fin q → K),
      (U : Set (Fin q → Fin q → Fin q → K)) =
        {x | ∀ u v w : Fin q, p₁ - 1 ≤ (u : ℕ) → p₂ - 1 ≤ (v : ℕ) → p₃ - 1 ≤ (w : ℕ) →
          x u v w = 0} ∧
      finrank K U = q ^ 3 - (q + 1 - p₁) * (q + 1 - p₂) * (q + 1 - p₃) ∧
      ∀ (A : Matrix (Fin p₁) (Fin q) K) (B : Matrix (Fin p₂) (Fin q) K)
        (C : Matrix (Fin p₃) (Fin q) K),
        ¬ Function.Surjective ((tensorMap A B C).comp U.subtype)

/-- R0209 Every nonzero subspace of three-way arrays over a set of at most 2^t elements compresses
  onto a full dyadic box of volume at least its dimension over 8(t + 1)³: for every field K of
  characteristic zero, every t ∈ ℕ, every finite set M with at most 2^t elements and every nonzero
  subspace U of K^(M×M×M), there are a, b, c ≤ t, an injective map σ : {0, …, 2^a − 1} → M and
  integer matrices B of size 2^b × M and C of size 2^c × M such that dim U ≤ 8(t + 1)³ 2^(a+b+c)
  and the map x ↦ (Σ_{u,v ∈ M} B(j,u) C(k,v) x(σ(i),u,v))_{i,j,k} maps U onto
  K^(2^a × 2^b × 2^c) -/
def DyadicBoxCompression : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t : ℕ) (M : Type) [Fintype M], Fintype.card M ≤ 2 ^ t →
    ∀ U : Submodule K (M → M → M → K), 0 < finrank K U →
    ∃ a b c : ℕ, a ≤ t ∧ b ≤ t ∧ c ≤ t ∧
      ∃ (σ : Fin (2 ^ a) → M) (B : Matrix (Fin (2 ^ b)) M ℤ) (C : Matrix (Fin (2 ^ c)) M ℤ),
        Function.Injective σ ∧ finrank K U ≤ 8 * (t + 1) ^ 3 * 2 ^ (a + b + c) ∧
        Function.Surjective ((compress (K := K) σ B C).comp U.subtype)

end Statements

end B0090
