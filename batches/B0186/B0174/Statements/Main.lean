module

public import B0034.Statements.Main
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0174.Statements

open Matrix Module

universe u

def pad {R : Type*} [Zero R] {n : ℕ} (M : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin M) (Fin M) R :=
  fun i j => if h : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

noncomputable def padDist {R : Type*} [Field R] {n n' : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) : ℕ :=
  (pad (max n n') A - pad (max n n') B).rank

abbrev relIdeal {F : Type*} [Field F] {g r : ℕ} (P : Fin r → FreeAlgebra F (Fin g)) :
    TwoSidedIdeal (FreeAlgebra F (Fin g)) :=
  TwoSidedIdeal.span (Set.range P)

/-- R0439 Failure of R0087 for triples: for every odd prime p, with m = p² + p and N = 11(p − 1)m,
  there are T, X, Y ∈ GL_N(ℚ) with diagonal T having eigenvalues 1, …, p − 1 each of multiplicity
  11m, (X − I)⁵ = (Y − I)⁵ = 0, XY = YX, TY = YT and rank(TX − XT) = 2m such that over every field
  of characteristic zero all T′, X′, Y′ of any common size with T′X′ = X′T′ and T′Y′ = Y′T′ satisfy
  max(rank(T − T′), rank(X − X′), rank(Y − Y′)) ≥ N/(644·10¹³) after zero padding -/
def RationalTriplesFar : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ T X Y : Matrix (Fin (11 * (p - 1) * (p ^ 2 + p))) (Fin (11 * (p - 1) * (p ^ 2 + p))) ℚ,
      Matrix.IsDiag T ∧ (∀ k, ∃ i : ℕ, 1 ≤ i ∧ i ≤ p - 1 ∧ T k k = i) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ p - 1 →
        (Finset.univ.filter fun k => T k k = i).card = 11 * (p ^ 2 + p)) ∧
      IsUnit T ∧ IsUnit X ∧ IsUnit Y ∧ (X - 1) ^ 5 = 0 ∧ (Y - 1) ^ 5 = 0 ∧
      X * Y = Y * X ∧ T * Y = Y * T ∧ (T * X - X * T).rank = 2 * (p ^ 2 + p) ∧
      ∀ (F : Type u) [Field F] [CharZero F] (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F),
        T' * X' = X' * T' → T' * Y' = Y' * T' →
          (11 * (p - 1) * (p ^ 2 + p) : ℝ) / (644 * 10 ^ 13) ≤
            max (padDist (T.map (algebraMap ℚ F)) T')
              (max (padDist (X.map (algebraMap ℚ F)) X') (padDist (Y.map (algebraMap ℚ F)) Y'))

/-- R0440 Failure of flexible rank stability for abelian Lie algebras of dimension at least three:
  for every field F of characteristic zero, k ≥ 3 and δ > 0 there are n ≥ 1 and A₁, …, A_k ∈ GL_n(F)
  with rank(A_iA_j − A_jA_i) < δn for all i, j such that for every n′ and all pairwise commuting B₁,
  …, B_k ∈ M_{n′}(F) some i satisfies rank(A_i − B_i) ≥ n/(644·10¹³) after zero padding -/
def AbelianLieRankObstruction : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F), 0 < n ∧ (∀ i, IsUnit (A i)) ∧
      (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) ∧
      ∀ (n' : ℕ) (B : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, B i * B j = B j * B i) →
        ∃ i, (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (A i) (B i)

/-- R0441 Failure of rank stability of ℤ^k, k ≥ 3, despite uniform rank stability over algebraically
  closed fields in R0401: for every field F of characteristic zero, k ≥ 3 and finite presentation ⟨S
  | ℛ⟩ of ℤ^k there is ε > 0 such that for every δ > 0 there are n ≥ 1 and A ∈ GL_n(F)^S with
  rank(r(A) − I) < δn for all r ∈ ℛ such that for every n′ and B ∈ GL_{n′}(F)^S satisfying all
  relators some s ∈ S satisfies rank(A_s − B_s) ≥ εn after zero padding -/
def ZkNotRankStableAnyPresentation : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
  ∀ (S : Type) [Fintype S] (rels : Set (FreeGroup S)), rels.Finite →
    Nonempty (PresentedGroup rels ≃* Multiplicative (Fin k → ℤ)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (n : ℕ) (A : S → Matrix.GeneralLinearGroup (Fin n) F), 0 < n ∧
        (∀ r ∈ rels, ((((FreeGroup.lift A r : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) - 1).rank : ℝ) < δ * n) ∧
        ∀ (n' : ℕ) (B : S → Matrix.GeneralLinearGroup (Fin n') F),
          (∀ r ∈ rels, FreeGroup.lift B r = 1) →
            ∃ s, ε * n ≤ padDist (A s : Matrix (Fin n) (Fin n) F) (B s : Matrix (Fin n') (Fin n') F)

def AlgebraRankObstruction (F : Type u) [Field F] (R : Type u) [CommRing R] [Algebra F R] : Prop :=
  ∀ (g r : ℕ) (P : Fin r → FreeAlgebra F (Fin g)) (φ : FreeAlgebra F (Fin g) →ₐ[F] R),
    Function.Surjective φ → TwoSidedIdeal.ker φ = relIdeal P →
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) F),
        0 < n ∧ (∀ j, ((FreeAlgebra.lift F A (P j)).rank : ℝ) < δ * n) ∧
        ∀ (m : ℕ) (B : Fin g → Matrix (Fin m) (Fin m) F), (∀ j, FreeAlgebra.lift F B (P j) = 0) →
          ∃ i, ε * n ≤ padDist (A i) (B i)

/-- R0442 Failure of rank stability beyond the two variables of R0261: for F[x₁, …, x_k] over any
  field F of characteristic zero with k ≥ 3 and for every finitely generated commutative F-algebra
  of Krull dimension at least three with F = ℂ, for every finite presentation by generators x₁, …,
  x_g and relations P₁, …, P_r in the free associative F-algebra there is ε > 0 such that for every
  δ > 0 there are n ≥ 1 and A ∈ M_n(F)^g with rank P_j(A) < δn for all j such that for every n′ and
  B ∈ M_{n′}(F)^g with P_j(B) = 0 for all j some i satisfies rank(A_i − B_i) ≥ εn after zero
  padding -/
def CommutativeAlgebraRankObstruction : Prop :=
  (∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
    AlgebraRankObstruction F (MvPolynomial (Fin k) F)) ∧
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R],
    3 ≤ ringKrullDim R → AlgebraRankObstruction ℂ R

/-- R0443 Almost commuting totally unimodular triples far in rank from commuting triples: for every
  δ > 0, with s = 2(⌈1/δ⌉ + 4), for every K ≥ 44·129600·s² there are K × K integer matrices T, X, Y
  with T a permutation matrix, X and Y 0/1 matrices, (X − I)⁵ = (Y − I)⁵ = 0, T, X, Y and their
  inverses totally unimodular with at most eleven nonzero entries per row and column, XY = YX, TY =
  YT and rank(TX − XT) ≤ δK such that over every field of characteristic zero all T′, X′, Y′ of any
  common size with T′X′ = X′T′ and T′Y′ = Y′T′ satisfy max(rank(T − T′), rank(X − X′), rank(Y − Y′))
  ≥ K/(31·10¹⁶) after zero padding -/
def IntegerTriplesFar : Prop :=
  ∀ δ : ℝ, 0 < δ →
    let s := 2 * (⌈1 / δ⌉₊ + 4)
    ∀ K ≥ 44 * s * (129600 * s), ∃ T X Y : Matrix (Fin K) (Fin K) ℤ,
    (∃ σ : Equiv.Perm (Fin K), T = σ.permMatrix ℤ) ∧
    (∀ i j, X i j = 0 ∨ X i j = 1) ∧ (∀ i j, Y i j = 0 ∨ Y i j = 1) ∧
    (X - 1) ^ 5 = 0 ∧ (Y - 1) ^ 5 = 0 ∧
    (∀ Z ∈ ({T, X, Y, T⁻¹, X⁻¹, Y⁻¹} : Set (Matrix (Fin K) (Fin K) ℤ)),
      Z.IsTotallyUnimodular ∧
      (∀ i, (Finset.univ.filter fun j => Z i j ≠ 0).card ≤ 11) ∧
      (∀ j, (Finset.univ.filter fun i => Z i j ≠ 0).card ≤ 11)) ∧
    X * Y = Y * X ∧ T * Y = Y * T ∧ ((T * X - X * T).rank : ℝ) ≤ δ * K ∧
    ∀ (F : Type u) [Field F] [CharZero F] (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F),
      T' * X' = X' * T' → T' * Y' = Y' * T' →
        (K : ℝ) / (31 * 10 ^ 16) ≤ max (padDist (T.map (Int.castRingHom F)) T')
          (max (padDist (X.map (Int.castRingHom F)) X') (padDist (Y.map (Int.castRingHom F)) Y'))

/-- R0444 Sharp graph height threshold for commuting tuples: with h as in R0078, for every r ≥ 1 and
  ε > 0 there is δ > 0 such that over every number field F, for every n and C₁, …, C_r ∈ GL_n(F)
  with rank(C_iC_j − C_jC_i) ≤ δn and h(C_i) ≤ (½ log 2 + δ)n for all i, j there are pairwise
  commuting monomial B₁, …, B_r ∈ GL_n(F) with rank(C_i − B_i) ≤ εn for all i. For every r ≥ 3 and
  τ, δ > 0 there are arbitrarily large n and totally unimodular C₁, …, C_r ∈ GL_n(ℤ) with
  rank(C_iC_j − C_jC_i) ≤ δn and h(C_i) ≤ (½ log 2 + τ)n for all i, j such that over every field of
  characteristic zero all pairwise commuting B₁, …, B_r of any common size satisfy rank(C_i − B_i) ≥
  min(1, 2τ/log(3/2))n/(155·10¹⁵) for some i after zero padding -/
def GraphHeightThreshold : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (C : Fin r → Matrix (Fin K) (Fin K) F),
        (∀ i, IsUnit (C i)) → (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) →
        (∀ i, B0034.Statements.graphHeight (C i) ≤ (Real.log 2 / 2 + δ) * K) →
        ∃ C' : Fin r → Matrix (Fin K) (Fin K) F,
          (∀ i, IsUnit (C' i) ∧ B0034.Statements.IsMonomial (C' i)) ∧
          (∀ i j, C' i * C' j = C' j * C' i) ∧ ∀ i, ((C i - C' i).rank : ℝ) ≤ ε * K) ∧
  ∀ r : ℕ, 3 ≤ r → ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
    ∃ (K : ℕ) (C : Fin r → Matrix (Fin K) (Fin K) ℤ),
      L < K ∧ (∀ i, IsUnit (C i) ∧ (C i).IsTotallyUnimodular) ∧
      (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) ∧
      (∀ i, B0034.Statements.graphHeight ((C i).map (algebraMap ℤ ℚ)) ≤
        (Real.log 2 / 2 + τ) * K) ∧
      ∀ (F : Type u) [Field F] [CharZero F] (N' : ℕ) (C' : Fin r → Matrix (Fin N') (Fin N') F),
        (∀ i j, C' i * C' j = C' j * C' i) →
        ∃ i, min 1 (2 * τ / Real.log (3 / 2)) / (155 * 10 ^ 15) * K ≤
          padDist ((C i).map (Int.castRingHom F)) (C' i)

/-- R0445 Rank stability near monomial matrices and with few nonzero minors: for every r ≥ 1 and ε >
  0 there is δ > 0 such that for every field F, every n and all C₁, …, C_r ∈ M_n(F) with rank(C_iC_j
  − C_jC_i) ≤ δn for all i, j, if for each i either C_i is within rank distance δn of a monomial
  matrix or rank C_i ≥ (1 − δ)n and log₂ m(C_i) ≤ rank C_i + δn with m as in R0077, there are
  pairwise commuting monomial B₁, …, B_r ∈ GL_n(F) with rank(C_i − B_i) ≤ εn for all i -/
def MonomialRankStability : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : Type) [Field F] (n : ℕ) (C : Fin r → Matrix (Fin n) (Fin n) F),
      (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * n) →
      (∀ i, (∃ M, B0034.Statements.IsMonomial M ∧ ((C i - M).rank : ℝ) ≤ δ * n) ∨
        ((1 - δ) * n ≤ (C i).rank ∧
          Real.logb 2 (B0034.Statements.minorCount (C i)) ≤ (C i).rank + δ * n)) →
      ∃ B : Fin r → Matrix (Fin n) (Fin n) F,
        (∀ i, IsUnit (B i) ∧ B0034.Statements.IsMonomial (B i)) ∧
        (∀ i j, B i * B j = B j * B i) ∧ ∀ i, ((C i - B i).rank : ℝ) ≤ ε * n

end B0174.Statements
