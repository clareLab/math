module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

namespace B0141.Statements
open Real

def StronglyIrreducible (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (j : ℤ) (r : ℕ) (m : Fin r → ℕ) (a : Fin r → ℤ), (∀ i, m i < n) →
    k • arctan n ≠ j • (π / 2) + ∑ i, a i • arctan (m i)

def ArctanIrreducible (n : ℕ) : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℕ) (a : Fin r → ℤ), (∀ i, 1 ≤ m i ∧ m i < n) →
    arctan n ≠ ∑ i, (a i : ℝ) * arctan (m i)

open scoped Classical in
noncomputable def countUpTo (P : ℕ → Prop) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter P).card

def HasNewPrimeFactorAbove (b X n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ X < p ∧ p ∣ n ^ 2 + b ∧ ∀ m < n, ¬p ∣ m ^ 2 + b

def HasPrimitiveDivisor (b n : ℕ) : Prop :=
  ∃ d : ℕ, 1 < d ∧ d ∣ n ^ 2 + b ∧ ∀ m : ℕ, 1 ≤ m → m < n → d.Coprime (m ^ 2 + b)

open scoped Classical in
noncomputable def dyadicCount (P : ℕ → Prop) (N : ℕ) : ℕ :=
  ((Finset.Ico N (2 * N)).filter P).card

def SquarefreeWithFewFactors (S : Finset ℕ) (x : ℕ) : Prop :=
  Squarefree ((x ^ 2 + 1) * (x ^ 2 + 3)) ∧
    ArithmeticFunction.cardFactors (x ^ 2 + 1) ≤ 5 ∧
    ArithmeticFunction.cardFactors (x ^ 2 + 3) ≤ 5 ∧
    ArithmeticFunction.cardFactors (x ^ 2 + 1) + ArithmeticFunction.cardFactors (x ^ 2 + 3) ≤ 7 ∧
    ∀ p ∈ S, ¬p ∣ (x ^ 2 + 1) * (x ^ 2 + 3)

/-- R0343 Primitive divisors of n² + 1 and of n² + 3, and irreducible arctangents, for more than
  0.557x of the n ≤ x: for b = 1 and for b = 3, for every integer K ≥ 4 and every sufficiently
  large integer N, at least 0.5571·N integers n with N ≤ n < 2N have a prime factor p > K·N of
  n² + b that divides no m² + b with 0 ≤ m < n, and for every sufficiently large real x more than
  0.557·x integers n with 1 ≤ n ≤ x have a primitive divisor of n² + b, an integer d > 1 dividing
  n² + b and coprime to m² + b for all integers 1 ≤ m < n; for every sufficiently large real x more
  than 0.557·x integers n with 1 ≤ n ≤ x satisfy k·arctan n ≠ j·π/2 + a₁·arctan m₁ + … +
  a_r·arctan m_r for all integers k ≥ 1, j, r ≥ 0, a₁, …, a_r and 0 ≤ m₁, …, m_r < n; and for
  every sufficiently large real x more than 0.557·x integers n with 1 ≤ n ≤ x satisfy arctan n ≠
  a₁·arctan m₁ + … + a_r·arctan m_r for all integers r ≥ 0, a₁, …, a_r and 1 ≤ m₁, …, m_r < n -/
def PrimitiveDivisorDensity : Prop :=
  (∀ b : ℕ, b = 1 ∨ b = 3 →
    (∀ K : ℕ, 4 ≤ K → ∀ᶠ N : ℕ in Filter.atTop,
      (0.5571 : ℝ) * N ≤ dyadicCount (HasNewPrimeFactorAbove b (K * N)) N) ∧
    (∀ᶠ x : ℝ in Filter.atTop, 0.557 * x < countUpTo (HasPrimitiveDivisor b) ⌊x⌋₊)) ∧
  (∀ᶠ x : ℝ in Filter.atTop, 0.557 * x < countUpTo StronglyIrreducible ⌊x⌋₊) ∧
  (∀ᶠ x : ℝ in Filter.atTop, 0.557 * x < countUpTo ArctanIrreducible ⌊x⌋₊)

/-- R0344 Simultaneous primitive divisors of n² + 1 and n² + 3 for more than 0.13393x of the
  n ≤ x: for every sufficiently large integer N and every integer K with 4 ≤ K and K³ ≤ ln N, at
  least 0.133932·N integers n with N ≤ n < 2N have a prime p > K·N dividing n² + 1 and no m² + 1
  with 0 ≤ m < n and a prime q > K·N dividing n² + 3 and no m² + 3 with 0 ≤ m < n; for every
  sufficiently large integer N and every integer X with N ≤ X and 544·X ≤ N·ln N, more than 0.132·N
  integers n with N ≤ n < 2N have such primes p > X and q > X; and for every sufficiently large
  real x, more than 0.13393·x integers n with 1 ≤ n ≤ x have both a primitive divisor of n² + 1 and
  of n² + 3, a primitive divisor of n² + b being an integer d > 1 dividing n² + b and coprime to
  m² + b for all integers 1 ≤ m < n -/
def SimultaneousPrimitiveDivisors : Prop :=
  (∀ᶠ N : ℕ in Filter.atTop, ∀ K : ℕ, 4 ≤ K → (K : ℝ) ^ 3 ≤ Real.log N →
    (0.133932 : ℝ) * N ≤ dyadicCount
      (fun x => HasNewPrimeFactorAbove 1 (K * N) x ∧ HasNewPrimeFactorAbove 3 (K * N) x) N) ∧
  (∀ᶠ N : ℕ in Filter.atTop, ∀ X : ℕ, N ≤ X → 544 * (X : ℝ) ≤ N * Real.log N →
    (0.132 : ℝ) * N <
      dyadicCount (fun x => HasNewPrimeFactorAbove 1 X x ∧ HasNewPrimeFactorAbove 3 X x) N) ∧
  (∀ᶠ x : ℝ in Filter.atTop, 0.13393 * x <
    countUpTo (fun n => HasPrimitiveDivisor 1 n ∧ HasPrimitiveDivisor 3 n) ⌊x⌋₊)

/-- R0345 Squarefree values of (x² + 1)(x² + 3) with at most 5 prime factors in each factor and 7
  in all, free of any set of primes of small reciprocal sum: for every sufficiently large integer N
  and every finite set S of primes p with N^(1/11) < p < N^(6/11), writing δ = Σ_{p ∈ S} 1/p, at
  least (1 − 250δ)·N/(250000·(ln N)²) integers x with N ≤ x < 2N have (x² + 1)(x² + 3) squarefree
  and divisible by no prime of S, Ω(x² + 1) ≤ 5, Ω(x² + 3) ≤ 5 and Ω(x² + 1) + Ω(x² + 3) ≤ 7 -/
def SquarefreeFewFactors : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 11) < p ∧ (p : ℝ) < (N : ℝ) ^ ((6 : ℝ) / 11)) →
    (1 - 250 * ∑ p ∈ S, (1 : ℝ) / p) * N ≤
      250000 * Real.log N ^ 2 * dyadicCount (SquarefreeWithFewFactors S) N

end B0141.Statements
