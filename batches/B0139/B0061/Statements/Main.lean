module

public import B0034.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace B0061.Statements

open Finset Matrix Filter Topology B0034.Statements

universe u

def kronPow {R : Type*} [CommRing R] {d : ℕ} (A : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) R :=
  Matrix.of fun x y =>
    ∏ l : Fin k, A (finFunctionFinEquiv.symm x l) (finFunctionFinEquiv.symm y l)

noncomputable def subRank {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (I J : Finset (Fin n)) : ℕ :=
  (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n)).rank

noncomputable def bernoulliAvg {n : ℕ} (a b : ℝ)
    (f : Finset (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
    a ^ I.card * (1 - a) ^ (n - I.card) * (b ^ J.card * (1 - b) ^ (n - J.card)) * f I J

noncomputable def uniformAvg {n : ℕ} (p q : ℕ)
    (f : Finset (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  (∑ I ∈ powersetCard p (univ : Finset (Fin n)), ∑ J ∈ powersetCard q (univ : Finset (Fin n)),
    f I J) / ((n.choose p : ℝ) * n.choose q)

noncomputable def minorCountOfSize {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (p : ℕ) : ℕ :=
  Nat.card {q : Finset (Fin n) × Finset (Fin n) // q.1.card = p ∧ minor B q.1 q.2 ≠ 0}

/-- R0129 Random submatrices of Kronecker powers of an invertible matrix that is not monomial
  have almost the largest possible rank: let K be a field, A a d × d matrix over K and N = d^k;
  for a, b ∈ [0, 1] let I and J be independent random subsets of {0, …, N − 1} containing each
  element independently with probability a and b respectively, and let r be the rank of the
  submatrix of the k-th Kronecker power A^⊗k with rows I and columns J; if A is invertible and not
  monomial, then E[r]/N → min(a, b) and E|r/N − min(a, b)| → 0 as k → ∞, uniformly in a and b,
  and E|r/N − min(a, b)| → 0 uniformly also when I and J are instead independent and uniform
  among the subsets of sizes ⌊aN⌋ and ⌊bN⌋; if A is monomial, then E[r] = abN for every k,
  a and b; for the 2 × 2 matrix A with rows (1, 1) and (0, 1), every k and all 0 < a < b < 1, the
  probability that r = min(|I|, |J|) is at most 1 − a(1 − b) + 2/((b − a)²·2^k) -/
def RandomSubmatrixRank : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K), IsUnit A → ¬ IsMonomial A →
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
          |bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) / (d : ℝ) ^ k -
              min a b| ≤ ε ∧
            bernoulliAvg a b
                (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) ≤ ε ∧
            uniformAvg ⌊a * (d : ℝ) ^ k⌋₊ ⌊b * (d : ℝ) ^ k⌋₊
                (fun I J => |(subRank (kronPow A k) I J : ℝ) / (d : ℝ) ^ k - min a b|) ≤ ε) ∧
    (∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) K), IsMonomial A →
      ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        bernoulliAvg a b (fun I J => (subRank (kronPow A k) I J : ℝ)) = a * b * (d : ℝ) ^ k) ∧
    ∀ (k : ℕ) (a b : ℝ), 0 < a → a < b → b < 1 →
      bernoulliAvg a b (fun I J =>
          if subRank (kronPow !![(1 : K), 1; 0, 1] k) I J = min I.card J.card then (1 : ℝ)
          else 0) ≤
        1 - a * (1 - b) + 2 / ((b - a) ^ 2 * 2 ^ k)

/-- R0130 Kronecker powers of an invertible matrix that is not monomial have 2^((2 + o(1))N)
  nonzero minors, against 2^N for a monomial matrix: let K be a field, A a d × d matrix over K and
  N = d^k, let m(B) be the number of nonzero minors of a square matrix B, counted as pairs (I, J)
  of row and column sets and including the empty minor 1, and m_p(B) the number of those of order
  p; if A is invertible and not monomial, then log₂ m(A^⊗k)/N → 2 and, for every 0 < a < 1,
  log₂ m_⌊aN⌋(A^⊗k)/N → 2h(a) as k → ∞, where h is the binary entropy function; if A is
  monomial, then m(A^⊗k) = 2^N for every k -/
def KroneckerMinorCount : Prop :=
  ∀ (K : Type u) [Field K] (d : ℕ) (A : Matrix (Fin d) (Fin d) K),
    (IsUnit A → ¬ IsMonomial A →
      Tendsto (fun k : ℕ => Real.logb 2 (minorCount (kronPow A k)) / (d : ℝ) ^ k) atTop
          (𝓝 2) ∧
        ∀ a : ℝ, 0 < a → a < 1 →
          Tendsto (fun k : ℕ =>
              Real.logb 2 (minorCountOfSize (kronPow A k) ⌊a * (d : ℝ) ^ k⌋₊) / (d : ℝ) ^ k)
            atTop (𝓝 (2 * (-(a * Real.logb 2 a) - (1 - a) * Real.logb 2 (1 - a))))) ∧
    (IsMonomial A → ∀ k : ℕ, minorCount (kronPow A k) = 2 ^ d ^ k)

end B0061.Statements
