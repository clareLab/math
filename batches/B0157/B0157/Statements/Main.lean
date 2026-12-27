module

public import B0061.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace B0157.Statements

open Finset Matrix B0034.Statements B0061.Statements

universe u

def kronProd {R : Type*} [CommRing R] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    Matrix (Fin (∏ i, d i)) (Fin (∏ i, d i)) R :=
  Matrix.of fun x y => ∏ i, A i (finPiFinEquiv.symm x i) (finPiFinEquiv.symm y i)

noncomputable def nonMonomialCount {R : Type*} [Zero R] {k : ℕ} {d : Fin k → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) : ℕ :=
  Nat.card {i : Fin k // ¬ IsMonomial (A i)}

/-- R0383 Explicit rate in the number of non-monomial factors for the expected rank of random
  submatrices of Kronecker products, and a converse: write N = ∏_{i<k} d_i and take I, J and r as in
  the Bernoulli model of R0129 with A_{k−1} ⊗ ⋯ ⊗ A_0 in place of A^⊗k. For every D ∈ ℕ, every field
  K, every k ∈ ℕ, all invertible d_i × d_i matrices A_i over K (0 ≤ i < k, 1 ≤ d_i ≤ D), m of which
  are not monomial, and all a, b ∈ [0, 1], 0 ≤ min(a, b) − E[r]/N ≤ 6000(D + 1)^2·2^D/√log(2 + m).
  For all D, m_0 ∈ ℕ with D ≥ 1, every field K, every k ∈ ℕ and all d_i × d_i matrices A_i over K (0
  ≤ i < k, 1 ≤ d_i ≤ D) of which at most m_0 are not monomial, at a = b = 1/2, 1/2 − E[r]/N ≥
  2^(−1−D^m_0) -/
def KroneckerProductRankClassification : Prop :=
  (∀ (D : ℕ) (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
      (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
      (∀ i, 1 ≤ d i ∧ d i ≤ D) → (∀ i, IsUnit (A i)) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
            ((∏ i, d i : ℕ) : ℝ) ∧
          min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
              ((∏ i, d i : ℕ) : ℝ) ≤
            6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A))) ∧
  ∀ (D m₀ : ℕ), 1 ≤ D → ∀ (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
    (∀ i, 1 ≤ d i ∧ d i ≤ D) → nonMonomialCount A ≤ m₀ →
    (1 / 2 : ℝ) ^ (1 + D ^ m₀) ≤
      1 / 2 - bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ)

/-- R0384 The normalised expected rank in R0129 need not converge faster than k^(−1/2): for every
  field K, every k ∈ ℕ and every a ∈ [0, 1], with A the 2 × 2 matrix over K with rows (1, 1) and (0,
  1), N = 2^k and I, J and r as in the Bernoulli model of R0129 with b = a, aN − E[r] ≥ a(1 −
  a)·C(k, ⌊k/2⌋), and a − E[r]/N ≥ a(1 − a)/(2√⌈k/2⌉) for k ≥ 1 -/
def UpperTriangularKroneckerRankDeficit : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
    a * (1 - a) * (k.choose (k / 2) : ℝ) ≤
        a * 2 ^ k - bernoulliAvg a a
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) ∧
      (1 ≤ k → a * (1 - a) / (2 * Real.sqrt ((k + 1) / 2 : ℕ)) ≤
        a - bernoulliAvg a a
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k)

end B0157.Statements
