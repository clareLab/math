module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

@[expose] public section

namespace B0034.Statements

open Finset Matrix

universe u

noncomputable def minor {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) : R :=
  if h : J.card = I.card then (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det else 0

noncomputable def minorCount {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  Nat.card {p : Finset (Fin n) × Finset (Fin n) // minor A p.1 p.2 ≠ 0}

def IsMonomial {R : Type*} [Zero R] {n : ℕ} (P : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, ∃! j, P i j ≠ 0) ∧ ∀ j, ∃! i, P i j ≠ 0

noncomputable def graphHeight {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ((∑ σ : K →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re)) / 2 +
      ∑ᶠ v : NumberField.FinitePlace K, Real.log (univ.sup' univ_nonempty
        fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2))) /
    Module.finrank ℚ K

/-- R0076 Two disjoint bases covering the ground set of a matroid with few bases can be paired so
  that every set of pairs has rank at most its size plus 312 times the logarithmic excess of the
  number of bases: for every matroid M whose ground set is the union of two disjoint n-element bases
  {b_1, …, b_n} and {c_1, …, c_n}, the number N of bases of M satisfies N ≥ 2^n, and there is a
  permutation σ of {1, …, n} such that r_M({b_i : i ∈ I} ∪ {c_σ(i) : i ∈ I}) ≤ |I| + 312·(log₂ N −
  n) for every I ⊆ {1, …, n} -/
def TwoBasesPairing : Prop :=
  ∀ (α : Type u) (n : ℕ) (M : Matroid α) (b c : Fin n → α),
    Function.Injective b → Function.Injective c → (∀ i j, b i ≠ c j) →
    M.E = Set.range b ∪ Set.range c → M.IsBase (Set.range b) → M.IsBase (Set.range c) →
    2 ^ n ≤ {S : Set α | M.IsBase S}.ncard ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
        ((M.eRk (b '' ↑I ∪ c '' (σ '' ↑I))).toNat : ℝ) ≤
          I.card + 312 * (Real.logb 2 {S : Set α | M.IsBase S}.ncard - n)

/-- R0077 Square matrices of nearly full rank with few nonzero minors are close in rank to monomial
  matrices over every field, with a converse: for every field K, every n and every n × n matrix A
  over K of rank r, let m(A) be the number of nonzero minors of A, counted as pairs (I, J) of row
  and column sets and including the empty minor 1; then m(A) ≥ 2^r, and there is a monomial n × n
  matrix P over K with rank(A − P) ≤ 1560·(log₂ m(A) − r) + 2(n − r); conversely, for every monomial
  n × n matrix P over K and every natural number b with rank(A − P) ≤ b, r ≥ n − b and m(A) ≤
  2^n·Σ_{0≤j≤min(2b, n)} C(n, j) -/
def FewMinorsNearMonomial : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    2 ^ A.rank ≤ minorCount A ∧
    (∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
      ((A - P).rank : ℝ) ≤
        1560 * (Real.logb 2 (minorCount A) - A.rank) + 2 * ((n : ℝ) - A.rank)) ∧
    ∀ (P : Matrix (Fin n) (Fin n) K) (b : ℕ), IsMonomial P → (A - P).rank ≤ b →
      n ≤ A.rank + b ∧
        minorCount A ≤ 2 ^ n * ∑ j ∈ range (min (2 * b) n + 1), n.choose j

/-- R0078 Over every number field, the graph height of a square matrix is at least half the
  logarithm of its number of nonzero minors, so matrices of nearly full rank and small graph height
  are close in rank to monomial matrices: for every number field K, every n and every n × n matrix A
  over K of rank r, let m(A) be the number of nonzero minors of A, counted as pairs (I, J) of row
  and column sets and including the empty minor 1, and let the graph height h(A) be the absolute
  logarithmic Arakelov height of the vector of these minors, with natural logarithms; then h(A) ≥
  (1/2)·log m(A) ≥ (r/2)·log 2, and there is a monomial n × n matrix P over K with rank(A − P) ≤
  1560·(2h(A)/log 2 − r) + 2(n − r) -/
def HeightNearMonomial : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    Real.log (minorCount A) / 2 ≤ graphHeight A ∧
      Real.log 2 / 2 * A.rank ≤ Real.log (minorCount A) / 2 ∧
      ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
        ((A - P).rank : ℝ) ≤
          1560 * (2 * graphHeight A / Real.log 2 - A.rank) + 2 * ((n : ℝ) - A.rank)

end B0034.Statements
