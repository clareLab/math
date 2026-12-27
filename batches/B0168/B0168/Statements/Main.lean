module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0168

open Module

def compressN {K : Type*} [Field K] {R : Type*} [CommRing R] (f : R →+* K) {d : ℕ}
    {M : Fin (d + 1) → Type*} [∀ i, Fintype (M i)] {p : Fin (d + 1) → ℕ}
    (σ : Fin (p 0) → M 0) (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R) :
    ((∀ i, M i) → K) →ₗ[K] ((∀ i, Fin (p i)) → K) where
  toFun x j := ∑ u : (∀ i : Fin d, M i.succ),
    (∏ i : Fin d, f (A i (j i.succ) (u i))) * x (Fin.cons (σ (j 0)) u)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

def tensorMapN {K : Type*} [Field K] {d : ℕ} {M : Fin d → Type*} [∀ i, Fintype (M i)]
    {p : Fin d → ℕ} (A : ∀ i, Matrix (Fin (p i)) (M i) K) :
    ((∀ i, M i) → K) →ₗ[K] ((∀ i, Fin (p i)) → K) where
  toFun x j := ∑ u, (∏ i, A i (j i) (u i)) * x u
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring

def IsCompressible {K : Type*} [Field K] {R : Type*} [CommRing R] (f : R →+* K) {d : ℕ}
    {M : Fin (d + 1) → Type*} [∀ i, Fintype (M i)]
    (U : Submodule K ((∀ i, M i) → K)) (p : Fin (d + 1) → ℕ) : Prop :=
  ∃ (σ : Fin (p 0) → M 0) (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R),
    Function.Injective σ ∧ Function.Surjective ((compressN f σ A).comp U.subtype)

namespace Statements

/-- R0421 Counting compression shapes, with a sharp dimension bound for infinite f(R): write [n] =
  {j ∈ ℕ | j < n}. For every field K, commutative ring R, unital ring homomorphism f : R → K, d ∈ ℕ,
  finite sets M₀, …, M_d and subspace U ≤ K^(∏_i M_i), call p ∈ ℕ^(d+1) attainable if some S ⊗ f(A₁)
  ⊗ ⋯ ⊗ f(A_d) maps U onto K^(∏_i [p_i]), with S consisting of p₀ distinct rows of the identity
  matrix on M₀ and A_i ∈ R^([p_i] × M_i) for 1 ≤ i ≤ d, applying f entrywise. The attainable shapes
  form a down-set in coordinatewise order. If f(R) is infinite, dim U is at most the number of
  attainable p with 1 ≤ p_i ≤ |M_i| for all i. For every field K, k ∈ ℕ, q ∈ ℕ^k and down-set D ⊆
  ∏_{i<k} [q_i] in coordinatewise order, U = span_K{e_u | u ∈ D} has dimension |D|. For each p ∈ ℕ^k
  with all p_i ≥ 1 and ∀ u ∈ D ∃ i, u_i + 1 < p_i, no tensor product of p_i × q_i matrices over K
  maps U onto K^(∏_i [p_i]). For each u ∈ D, with p_i = u_i + 1, the tensor product of the first p_i
  rows of the q_i × q_i identity matrices over K maps U onto K^(∏_i [p_i]). -/
def CompressionShapeCount : Prop :=
  (∀ (K : Type) [Field K] (R : Type) [CommRing R] (f : R →+* K) (d : ℕ)
    (M : Fin (d + 1) → Type) [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)),
    (∀ p p' : Fin (d + 1) → ℕ, p' ≤ p → IsCompressible f U p → IsCompressible f U p') ∧
    ((Set.range f).Infinite →
      finrank K U ≤ Nat.card {p : Fin (d + 1) → ℕ //
        (∀ i, 1 ≤ p i ∧ p i ≤ Fintype.card (M i)) ∧ IsCompressible f U p})) ∧
  ∀ (K : Type) [Field K] (k : ℕ) (q : Fin k → ℕ) (D : Finset (∀ i, Fin (q i))),
    (∀ u ∈ D, ∀ v, v ≤ u → v ∈ D) →
    ∃ U : Submodule K ((∀ i, Fin (q i)) → K),
      (U : Set ((∀ i, Fin (q i)) → K)) = {x | ∀ u, u ∉ D → x u = 0} ∧ finrank K U = D.card ∧
      (∀ p : Fin k → ℕ, (∀ i, 1 ≤ p i) → (∀ u ∈ D, ∃ i, (u i : ℕ) + 1 < p i) →
        ∀ A : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K,
          ¬ Function.Surjective ((tensorMapN A).comp U.subtype)) ∧
      ∀ u ∈ D, Function.Surjective ((tensorMapN fun i =>
        (1 : Matrix (Fin (q i)) (Fin (q i)) K).submatrix (Fin.castLE (u i).isLt) id).comp
          U.subtype)

/-- R0422 Exact dimension threshold for compression onto boxes with positive sides, sharpening R0207
  and extending R0208: with [n] and attainability as in R0421, for every field K, commutative ring
  R, unital ring homomorphism f : R → K with infinite image, d ∈ ℕ, finite sets M₀, …, M_d of sizes
  q_i, p ∈ ℕ^(d+1) and subspace U ≤ K^(∏_i M_i), if ∏_i q_i < dim U + ∏_i max(q_i + 1 − p_i, 0),
  then p is attainable. For every field K, k ∈ ℕ and q, p ∈ ℕ^k with all p_i ≥ 1, the subspace U of
  arrays x ∈ K^(∏_{i<k} [q_i]) with x(u) = 0 whenever u_i ≥ p_i − 1 for every i has dimension ∏_i
  q_i − ∏_i max(q_i + 1 − p_i, 0), and no tensor product of p_i × q_i matrices over K maps U onto
  K^(∏_i [p_i]). -/
def CompressionThreshold : Prop :=
  (∀ (K : Type) [Field K] (R : Type) [CommRing R] (f : R →+* K), (Set.range f).Infinite →
    ∀ (d : ℕ) (M : Fin (d + 1) → Type) [∀ i, Fintype (M i)] (p : Fin (d + 1) → ℕ)
      (U : Submodule K ((∀ i, M i) → K)),
      ∏ i, Fintype.card (M i) < finrank K U + ∏ i, (Fintype.card (M i) + 1 - p i) →
      IsCompressible f U p) ∧
  ∀ (K : Type) [Field K] (k : ℕ) (q p : Fin k → ℕ), (∀ i, 1 ≤ p i) →
    ∃ U : Submodule K ((∀ i, Fin (q i)) → K),
      (U : Set ((∀ i, Fin (q i)) → K)) = {x | ∀ u, (∀ i, p i - 1 ≤ (u i : ℕ)) → x u = 0} ∧
      finrank K U = ∏ i, q i - ∏ i, (q i + 1 - p i) ∧
      ∀ A : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K,
        ¬ Function.Surjective ((tensorMapN A).comp U.subtype)

/-- R0423 Compression volumes and the optimal order of the dyadic loss for fixed d, sharpening
  R0209: with [n] and attainability as in R0421, for every field K, commutative ring R, unital ring
  homomorphism f : R → K with infinite image, d ∈ ℕ, finite sets M₀, …, M_d of sizes q_i and nonzero
  subspace U ≤ K^(∏_i M_i), there is an attainable p ∈ ℕ^(d+1) with all p_i ≥ 1 such that, for V =
  ∏_i p_i, dim U ≤ |{u ∈ ℕ^(d+1) | (∀ i, 1 ≤ u_i ≤ q_i) ∧ ∏_i u_i ≤ V}| and dim U ≤ V ∏_{i=1}^d
  H_{q_i}, where H_n is the nth harmonic number. For every t ∈ ℕ with all q_i ≤ 2^t there exists a ∈
  ℕ^(d+1) with all a_i ≤ t such that (2^{a_i})_i is attainable and dim U ≤ 2(t + 1)^d 2^(∑_i a_i).
  For every field K and t, d ∈ ℕ, the subspace U of arrays x ∈ K^([2^t]^(d+1)) with x(u) = 0
  whenever ∏_i (u_i + 1) > 2^t satisfies binom(t, d) 2^t ≤ 2^d dim U. For p ∈ ℕ^(d+1), if a tensor
  product of p_i × 2^t matrices over K maps U onto K^(∏_i [p_i]), then ∏_i p_i ≤ 2^t. -/
def CompressionVolume : Prop :=
  (∀ (K : Type) [Field K] (R : Type) [CommRing R] (f : R →+* K), (Set.range f).Infinite →
    ∀ (d : ℕ) (M : Fin (d + 1) → Type) [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)),
      0 < finrank K U →
      (∃ (p : Fin (d + 1) → ℕ) (σ : Fin (p 0) → M 0)
        (A : ∀ i : Fin d, Matrix (Fin (p i.succ)) (M i.succ) R),
        (∀ i, 1 ≤ p i) ∧ Function.Injective σ ∧
        Function.Surjective ((compressN f σ A).comp U.subtype) ∧
        finrank K U ≤ Nat.card {u : Fin (d + 1) → ℕ //
          (∀ i, 1 ≤ u i ∧ u i ≤ Fintype.card (M i)) ∧ ∏ i, u i ≤ ∏ i, p i} ∧
        (finrank K U : ℚ) ≤ (∏ i : Fin d, harmonic (Fintype.card (M i.succ))) * ∏ i, (p i : ℚ)) ∧
      ∀ t : ℕ, (∀ i, Fintype.card (M i) ≤ 2 ^ t) →
        ∃ a : Fin (d + 1) → ℕ, (∀ i, a i ≤ t) ∧
          ∃ (σ : Fin (2 ^ a 0) → M 0)
            (A : ∀ i : Fin d, Matrix (Fin (2 ^ a i.succ)) (M i.succ) R),
            Function.Injective σ ∧ finrank K U ≤ 2 * (t + 1) ^ d * 2 ^ (∑ i, a i) ∧
            Function.Surjective ((compressN f (p := fun i => 2 ^ a i) σ A).comp U.subtype)) ∧
  ∀ (K : Type) [Field K] (t d : ℕ),
    ∃ U : Submodule K ((Fin (d + 1) → Fin (2 ^ t)) → K),
      (U : Set ((Fin (d + 1) → Fin (2 ^ t)) → K)) =
        {x | ∀ u, 2 ^ t < ∏ i, ((u i : ℕ) + 1) → x u = 0} ∧
      t.choose d * 2 ^ t ≤ 2 ^ d * finrank K U ∧
      ∀ (p : Fin (d + 1) → ℕ) (A : ∀ i, Matrix (Fin (p i)) (Fin (2 ^ t)) K),
        Function.Surjective ((tensorMapN A).comp U.subtype) → ∏ i, p i ≤ 2 ^ t

end Statements

end B0168
