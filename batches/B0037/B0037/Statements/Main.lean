module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.MetricSpace.Defs

@[expose] public section

namespace B0037.Statements

open Module Filter Topology

universe u v w w₁ w₂

structure FinMod (K : Type u) (R : Type v) [Field K] [Ring R] [Algebra K R] where
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  [isModuleK : Module K carrier]
  [isScalarTower : IsScalarTower K R carrier]
  [isFiniteDimensional : FiniteDimensional K carrier]

attribute [instance] FinMod.isAddCommGroup FinMod.isModule FinMod.isModuleK
  FinMod.isScalarTower FinMod.isFiniteDimensional

section Defs

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

noncomputable def FinMod.dim (M : FinMod.{u, v, w} K R) : ℕ := finrank K M.carrier

abbrev Mat (S : Type*) := Σ k l : ℕ, Matrix (Fin (k + 1)) (Fin (l + 1)) S

def Mat.map {S S' : Type*} (f : S → S') (A : Mat S) : Mat S' := ⟨A.1, A.2.1, A.2.2.map f⟩

def matAct (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    {ι κ : Type*} [Fintype κ] (A : Matrix ι κ R) : (κ → M) →ₗ[K] (ι → M) :=
  LinearMap.pi fun i => ∑ j, (DistribSMul.toLinearMap K M (A i j)).comp (LinearMap.proj j)

noncomputable def normRank (M : FinMod.{u, v, w} K R) (A : Mat R) : ℝ :=
  (finrank K (LinearMap.range (matAct (K := K) M.carrier A.2.2)) : ℝ) / M.dim

def blockMat {S : Type*} [Zero S] {k l k' l' : ℕ} (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
    (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) S) (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S) :
    Mat S :=
  ⟨k + k' + 1, l + l' + 1,
    Matrix.reindex (finSumFinEquiv.trans (finCongr (by omega)))
      (finSumFinEquiv.trans (finCongr (by omega))) (Matrix.fromBlocks A 0 C B)⟩

def IsSylvester {S : Type*} [Ring S] (r : Mat S → ℝ) : Prop :=
  r ⟨0, 0, 1⟩ = 1 ∧
  (∀ {k l k' l' : ℕ} (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
      (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S),
      r (blockMat A 0 B) = r ⟨k, l, A⟩ + r ⟨k', l', B⟩) ∧
  (∀ {k l k' l' : ℕ} (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
      (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) S) (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S),
      r ⟨k, l, A⟩ + r ⟨k', l', B⟩ ≤ r (blockMat A C B)) ∧
  (∀ {k m l : ℕ} (A : Matrix (Fin (k + 1)) (Fin (m + 1)) S)
      (B : Matrix (Fin (m + 1)) (Fin (l + 1)) S),
      r ⟨k, l, A * B⟩ ≤ r ⟨k, m, A⟩ ∧ r ⟨k, l, A * B⟩ ≤ r ⟨m, l, B⟩)

abbrev Syl (S : Type*) [Ring S] := {r : Mat S → ℝ // IsSylvester r}

def EpsClose (ε : ℝ) (M N : FinMod.{u, v, w} K R) : Prop :=
  ∃ (P : Submodule R M.carrier) (Q : Submodule R N.carrier), Nonempty (P ≃ₗ[R] Q) ∧
    (1 - ε) * M.dim ≤ finrank K P ∧ (1 - ε) * N.dim ≤ finrank K Q

def Hyperfinite (H : Set (FinMod.{u, v, w} K R)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ M ∈ H, ∃ (s : ℕ) (P : Fin s → Submodule R M.carrier),
    iSupIndep P ∧ (∀ i, finrank K (P i) ≤ L) ∧ (1 - η) * M.dim ≤ finrank K ↥(⨆ i, P i)

def jointImage {t : ℕ} (A : Fin t → FinMod.{u, v, w₁} K R) (U : ∀ c, Submodule K (A c).carrier)
    (Y : FinMod.{u, v, w₂} K R) : Submodule K Y.carrier :=
  ⨆ c, ⨆ f : (A c).carrier →ₗ[R] Y.carrier, (U c).map (f.restrictScalars K)

def FinMod.pow (M : FinMod.{u, v, w} K R) (k : ℕ) : FinMod.{u, v, w} K R := ⟨Fin k → M.carrier⟩

def FinMod.ofSubmodule (M : FinMod.{u, v, w} K R) (P : Submodule R M.carrier) :
    FinMod.{u, v, w} K R :=
  { carrier := P
    isFiniteDimensional :=
      Module.Finite.of_injective (P.subtype.restrictScalars K) P.injective_subtype }

def IsStableParameter (p : FinMod.{u, v, w} K R → ℝ) : Prop :=
  (∃ C : ℝ, ∀ M, |p M| ≤ C) ∧
  (∀ M N : FinMod.{u, v, w} K R, Nonempty (M.carrier ≃ₗ[R] N.carrier) → p M = p N) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (M : FinMod.{u, v, w} K R) (P : Submodule R M.carrier),
      (1 - δ) * M.dim ≤ finrank K P → |p M - p (M.ofSubmodule P)| < ε) ∧
  ∀ M : FinMod.{u, v, w} K R, ∃ x : ℝ, Tendsto (fun k => p (M.pow k)) atTop (𝓝 x)

def IsTestable (p : FinMod.{u, v, w} K R → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (t : ℕ) (T : Fin t → Mat R) (n : ℕ) (F : (Fin t → ℝ) → ℝ),
    0 < δ ∧ 1 ≤ n ∧ ∀ M : FinMod.{u, v, w} K R, n ≤ M.dim → ∀ x : Fin t → ℝ,
      (∀ i, |x i - normRank M (T i)| ≤ δ) → |F x - p M| ≤ ε

end Defs

def kroneckerSet (K : Type u) [Field K] (m : ℕ) : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) K) :=
  {A | (∀ j : Fin m, A 0 j.succ = 0) ∧ (∀ i j : Fin m, i ≠ j → A i.succ j.succ = 0) ∧
    ∀ i j : Fin m, A i.succ i.succ = A j.succ j.succ}

theorem kroneckerSet_mul_mem {K : Type u} [Field K] {m : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A ∈ kroneckerSet K m)
    (hB : B ∈ kroneckerSet K m) : A * B ∈ kroneckerSet K m := by
  obtain ⟨hA0, hA1, hA2⟩ := hA
  obtain ⟨hB0, hB1, hB2⟩ := hB
  have diag : ∀ i : Fin m, (A * B) i.succ i.succ = A i.succ i.succ * B i.succ i.succ := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ, hB0 i, mul_zero, zero_add,
      Finset.sum_eq_single i (fun k _ hk => by rw [hA1 i k (Ne.symm hk), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)]
  refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, hB0 j, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [hA0 k, zero_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, hB0 j, mul_zero, zero_add,
      Finset.sum_eq_single i (fun k _ hk => by rw [hA1 i k (Ne.symm hk), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), hB1 i j hij, mul_zero]
  · rw [diag, diag, hA2 i j, hB2 i j]

theorem kroneckerSet_add_mem {K : Type u} [Field K] {m : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A ∈ kroneckerSet K m)
    (hB : B ∈ kroneckerSet K m) : A + B ∈ kroneckerSet K m := by
  obtain ⟨hA0, hA1, hA2⟩ := hA
  obtain ⟨hB0, hB1, hB2⟩ := hB
  refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · rw [Matrix.add_apply, hA0 j, hB0 j, add_zero]
  · rw [Matrix.add_apply, hA1 i j hij, hB1 i j hij, add_zero]
  · rw [Matrix.add_apply, Matrix.add_apply, hA2 i j, hB2 i j]

theorem kroneckerSet_algebraMap_mem {K : Type u} [Field K] {m : ℕ} (r : K) :
    algebraMap K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) r ∈ kroneckerSet K m := by
  refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · simp [Matrix.algebraMap_matrix_apply, (Fin.succ_ne_zero j).symm]
  · simp [Matrix.algebraMap_matrix_apply, hij]
  · simp [Matrix.algebraMap_matrix_apply]

def kronecker (K : Type u) [Field K] (m : ℕ) :
    Subalgebra K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) where
  carrier := kroneckerSet K m
  mul_mem' := kroneckerSet_mul_mem
  add_mem' := kroneckerSet_add_mem
  algebraMap_mem' := kroneckerSet_algebraMap_mem

/-- R0082 Close dimensions and close normalised ranks of finitely many matrices give large
  isomorphic submodules over finite fields when one module lies in a hyperfinite set, and not over
  infinite fields: for a field K and a finite-dimensional K-algebra R, a module is a
  finite-dimensional left R-module on which K acts through R, dim is the dimension over K,
  submodules and isomorphisms are over R, a matrix is a k × l matrix over R with k, l ≥ 1, and the
  normalised rank rk_M(A) of a matrix A on a module M ≠ 0 is the dimension of the image of the map
  M^l → M^k, v ↦ (Σ_j A_ij v_j)_i, divided by dim M; a Sylvester rank function is a real function r
  on matrices with r(1) = 1 for the 1 × 1 identity matrix, r([[A, 0], [0, B]]) = r(A) + r(B),
  r([[A, 0], [C, B]]) ≥ r(A) + r(B), r(AB) ≤ r(A) and r(AB) ≤ r(B) for all matrices A, B and C of
  compatible sizes, and the set of Sylvester rank functions carries the topology of pointwise
  convergence; a set H of modules is hyperfinite if for every η > 0 there is a natural number L such
  that every M in H has submodules P_1, …, P_s, for some natural number s, whose sum is direct, each
  of dimension at most L, with dim(P_1 + … + P_s) ≥ (1 − η) dim M; modules M and N are ε-close if
  there are isomorphic submodules P ⊆ M and Q ⊆ N with dim P ≥ (1 − ε) dim M and
  dim Q ≥ (1 − ε) dim N; then for every finite field K, every finite-dimensional K-algebra R and
  every hyperfinite set H of modules, rk_M is a Sylvester rank function for every module M ≠ 0, for
  every ε > 0 there are matrices A_1, …, A_t and δ > 0 such that every M in H and every module N ≠ 0
  with 1 − δ ≤ dim M/dim N ≤ 1 + δ and |rk_M(A_i) − rk_N(A_i)| < δ for all i are ε-close, and for
  every metric d on the set of Sylvester rank functions that induces its topology and every ε > 0
  there is δ > 0 such that every M in H and every module N ≠ 0 with 1 − δ ≤ dim M/dim N ≤ 1 + δ and
  d(rk_M, rk_N) < δ are ε-close; and for every infinite field K, with R the K-algebra of the 3 × 3
  matrices [[a, 0, 0], [b, c, 0], [d, 0, c]] with a, b, c and d in K (the Kronecker algebra), the
  set of two-dimensional modules is hyperfinite, for all matrices A_1, …, A_t there are
  two-dimensional modules M and N that are not 1/4-close and satisfy rk_M(A_i) = rk_N(A_i) for all
  i, and, if K is countable, for every metric d as above and every δ > 0 there are two-dimensional
  modules M and N that are not 1/4-close and satisfy d(rk_M, rk_N) < δ -/
def EpsCloseFiniteFields : Prop :=
  (∀ (K : Type u) (R : Type v) [Field K] [Fintype K] [Ring R] [Algebra K R]
      [FiniteDimensional K R] (H : Set (FinMod.{u, v, w} K R)), Hyperfinite H →
      (∀ M : FinMod.{u, v, w} K R, 0 < M.dim → IsSylvester (normRank M)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (t : ℕ) (T : Fin t → Mat R) (δ : ℝ), 0 < δ ∧
        ∀ M ∈ H, ∀ N : FinMod.{u, v, w} K R, 0 < N.dim →
          1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
          (∀ i, |normRank M (T i) - normRank N (T i)| < δ) → EpsClose ε M N) ∧
      ∀ d : MetricSpace (Syl R),
        d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Syl R)) →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ M ∈ H, ∀ N : FinMod.{u, v, w} K R, ∀ x y : Syl R,
            x.1 = normRank M → y.1 = normRank N → 0 < N.dim →
            1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
            @dist (Syl R) d.toDist x y < δ → EpsClose ε M N) ∧
  (∀ (K : Type u) [Field K] [Infinite K],
      Hyperfinite {M : FinMod.{u, u, u} K ↥(kronecker K 2) | M.dim = 2} ∧
      (∀ (t : ℕ) (T : Fin t → Mat ↥(kronecker K 2)),
        ∃ M N : FinMod.{u, u, u} K ↥(kronecker K 2), M.dim = 2 ∧ N.dim = 2 ∧
          (∀ i, normRank M (T i) = normRank N (T i)) ∧ ¬ EpsClose (1 / 4) M N) ∧
      (Countable K → ∀ d : MetricSpace (Syl ↥(kronecker K 2)),
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))) →
        ∀ δ : ℝ, 0 < δ → ∃ (M N : FinMod.{u, u, u} K ↥(kronecker K 2))
            (x y : Syl ↥(kronecker K 2)), M.dim = 2 ∧ N.dim = 2 ∧ x.1 = normRank M ∧
          y.1 = normRank N ∧ @dist _ d.toDist x y < δ ∧ ¬ EpsClose (1 / 4) M N))

/-- R0083 Over a finite field, the least kernel dimension of a homomorphism from a direct sum of
  copies of fixed modules into a module is the largest deficiency of a tuple of subspaces up to an
  additive constant: for a finite field K with q elements and a finite-dimensional K-algebra R, a
  module is a finite-dimensional left R-module on which K acts through R, and dim is the dimension
  over K; let A_1, …, A_t and Y be modules, m_1, …, m_t natural numbers and B the direct sum of m_c
  copies of A_c over all c; for a tuple U = (U_1, …, U_t) of K-subspaces U_c ⊆ A_c let E_U(Y) be the
  sum over c of the images f(U_c) under all R-linear maps f : A_c → Y, call
  Σ_c m_c dim U_c − dim E_U(Y) the deficiency of U, and let L be the number of such tuples; then
  every R-linear map F : B → Y satisfies Σ_c m_c dim U_c ≤ dim ker F + dim E_U(Y) for every tuple U,
  and for every natural number β such that Σ_c m_c dim U_c ≤ dim E_U(Y) + β for every tuple U, some
  R-linear map F : B → Y has q^(dim ker F) ≤ L·q^β -/
def CommonMapKernel : Prop :=
  ∀ (K : Type u) (R : Type v) [Field K] [Fintype K] [Ring R] [Algebra K R] [FiniteDimensional K R]
    (t : ℕ) (A : Fin t → FinMod.{u, v, w} K R) (m : Fin t → ℕ) (Y : FinMod.{u, v, w} K R),
    (∀ (F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier)
        (U : ∀ c, Submodule K (A c).carrier),
        ∑ c, m c * finrank K (U c) ≤ finrank K (LinearMap.ker F) + finrank K (jointImage A U Y)) ∧
    ∀ β : ℕ, (∀ U : ∀ c, Submodule K (A c).carrier,
        ∑ c, m c * finrank K (U c) ≤ finrank K (jointImage A U Y) + β) →
      ∃ F : (∀ c, Fin (m c) → (A c).carrier) →ₗ[R] Y.carrier,
        Fintype.card K ^ finrank K (LinearMap.ker F) ≤
          Nat.card (∀ c, Submodule K (A c).carrier) * Fintype.card K ^ β

/-- R0084 Over a finite field, a sequence of modules whose normalised ranks approach those of a
  hyperfinite sequence is hyperfinite: for a finite field K and a finite-dimensional K-algebra R, a
  module is a finite-dimensional left R-module on which K acts through R, dim is the dimension over
  K, submodules are over R, a matrix is a k × l matrix over R with k, l ≥ 1, and the normalised rank
  rk_M(A) of a matrix A on a module M ≠ 0 is the dimension of the image of the map M^l → M^k,
  v ↦ (Σ_j A_ij v_j)_i, divided by dim M; a sequence of modules is hyperfinite if for every η > 0
  there is a natural number L such that every term M has submodules P_1, …, P_s, for some natural
  number s, whose sum is direct, each of dimension at most L, with
  dim(P_1 + … + P_s) ≥ (1 − η) dim M; then for all sequences M_n and N_n of nonzero modules such
  that rk_{M_n}(A) − rk_{N_n}(A) tends to 0 as n → ∞ for every matrix A, if M_n is hyperfinite then
  N_n is hyperfinite -/
def HyperfiniteByRanks : Prop :=
  ∀ (K : Type u) (R : Type v) [Field K] [Fintype K] [Ring R] [Algebra K R] [FiniteDimensional K R]
    (M : ℕ → FinMod.{u, v, w₁} K R) (N : ℕ → FinMod.{u, v, w₂} K R),
    (∀ n, 0 < (M n).dim) → (∀ n, 0 < (N n).dim) →
    (∀ A : Mat R, Tendsto (fun n => normRank (M n) A - normRank (N n) A) atTop (𝓝 0)) →
    Hyperfinite (Set.range M) → Hyperfinite (Set.range N)

/-- R0085 Every stable module parameter is testable over a finite field when all modules form a
  hyperfinite set: for a finite field K and a finite-dimensional K-algebra R, a module is a
  finite-dimensional left R-module on which K acts through R, dim is the dimension over K,
  submodules and isomorphisms are over R, M^k is the direct sum of k copies of a module M, a matrix
  is a k × l matrix over R with k, l ≥ 1, and the normalised rank rk_M(A) of a matrix A on a module
  M ≠ 0 is the dimension of the image of the map M^l → M^k, v ↦ (Σ_j A_ij v_j)_i, divided by dim M;
  a set H of modules is hyperfinite if for every η > 0 there is a natural number L such that every M
  in H has submodules P_1, …, P_s, for some natural number s, whose sum is direct, each of dimension
  at most L, with dim(P_1 + … + P_s) ≥ (1 − η) dim M; a real function p on modules is a stable
  parameter if it is bounded, p(M) = p(N) whenever M and N are isomorphic, for every ε > 0 there is
  δ > 0 with |p(M) − p(P)| < ε for every module M and every submodule P of M with
  dim P ≥ (1 − δ) dim M, and p(M^k) converges as k → ∞ for every module M; p is testable if for
  every ε > 0 there are δ > 0, matrices A_1, …, A_t, a natural number n ≥ 1 and a function F from
  ℝ^t to ℝ such that |F(x) − p(M)| ≤ ε for every module M with dim M ≥ n and every x in ℝ^t with
  |x_i − rk_M(A_i)| ≤ δ for all i; then if the set of all modules is hyperfinite, every stable
  parameter is testable -/
def StableTestable : Prop :=
  ∀ (K : Type u) (R : Type v) [Field K] [Fintype K] [Ring R] [Algebra K R] [FiniteDimensional K R],
    Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R)) →
    ∀ p : FinMod.{u, v, w} K R → ℝ, IsStableParameter p → IsTestable p

end B0037.Statements
