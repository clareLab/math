module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0091.Statements

universe u v w

open Matrix

/-- R0210 Mean logarithmic image sizes modulo prime powers of a map from a finite group to integer
  matrices are at most 120009 times those of its additivity defects up to p-adic valuations of
  gcds of minors, whose logarithms average at most nine times the mean height: for every finite
  group G, all finite index sets m and n, every map F from G to the m × n integer matrices, every
  finite set S of primes and all natural numbers k_p, with D(x, y) = F(xy) − F(x) − F(y), N_q(T)
  the number of elements of the image of the map from (ℤ/q)^n to (ℤ/q)^m given by T modulo q,
  d(T) the gcd of the r × r minors of T for r the rank of T over ℚ, h(T) = ½·log det(I + TᵀT),
  E the average over G, v_p the exponent of p and
  B_p = max(0, E_x log N_q(F(x))/120009 − E_{x, y} log N_q(D(x, y))) for q = p^(k_p),
  B_p ≤ E_{x, y} v_p(d(D(x, y)))·log p for every p in S and
  E_{x, y} log d(D(x, y)) ≤ 9·E_x h(F(x)) -/
def IntegralNearAdditiveFiniteGroups : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (m : Type v) (n : Type w) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : G → Matrix m n ℤ) (S : Finset ℕ) (k : ℕ → ℕ),
    (∀ p ∈ S, p.Prime) →
    let D : G → G → Matrix m n ℤ := fun x y => F (x * y) - F x - F y
    let N : ℕ → Matrix m n ℤ → ℝ := fun q T =>
      Real.log (Nat.card (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin))
    let d : Matrix m n ℤ → ℤ := fun T =>
      (Finset.univ : Finset ((Fin (T.map (Int.cast : ℤ → ℚ)).rank ↪ m) ×
        (Fin (T.map (Int.cast : ℤ → ℚ)).rank ↪ n))).gcd fun e => (T.submatrix e.1 e.2).det
    let h : Matrix m n ℤ → ℝ := fun T =>
      Real.log (1 + (T.map (Int.cast : ℤ → ℝ))ᵀ * T.map (Int.cast : ℤ → ℝ)).det / 2
    let g : ℝ := Fintype.card G
    let B : ℕ → ℝ := fun p => max 0 ((∑ x, N (p ^ k p) (F x)) / (120009 * g) -
      (∑ x, ∑ y, N (p ^ k p) (D x y)) / g ^ 2)
    (∀ p ∈ S, B p ≤ (∑ x, ∑ y, ((d (D x y)).natAbs.factorization p : ℝ)) * Real.log p / g ^ 2) ∧
      (∑ x, ∑ y, Real.log (d (D x y) : ℝ)) / g ^ 2 ≤ 9 * (∑ x, h (F x)) / g

/-- R0211 Multiples of the identity on cyclic groups attain the bounds of R0210 in order of
  magnitude: for all natural numbers m ≥ 1 and n, with F(x) = x̄·I_n for x in ℤ/m and
  x̄ in {0, …, m − 1} its representative, D(x, y) = F(x + y) − F(x) − F(y), N_q, d, h, E and B_p
  as in R0210 for G = ℤ/m, S the set of primes dividing m and k_p the exponent of p in m,
  Σ_{p ∈ S} B_p ≥ n·log m/240018, E_{x, y} log d(D(x, y)) = (m − 1)/(2m)·n·log m,
  E_x h(F(x)) ≤ n·log m and the average over x and y of the rank of D(x, y) over ℚ is
  (m − 1)/(2m)·n -/
def IntegralNearAdditiveCyclic : Prop :=
  ∀ (m n : ℕ) [NeZero m],
    let F : ZMod m → Matrix (Fin n) (Fin n) ℤ := fun x =>
      (x.val : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
    let D : ZMod m → ZMod m → Matrix (Fin n) (Fin n) ℤ := fun x y => F (x + y) - F x - F y
    let N : ℕ → Matrix (Fin n) (Fin n) ℤ → ℝ := fun q T =>
      Real.log (Nat.card (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin))
    let d : Matrix (Fin n) (Fin n) ℤ → ℤ := fun T =>
      (Finset.univ : Finset ((Fin (T.map (Int.cast : ℤ → ℚ)).rank ↪ Fin n) ×
        (Fin (T.map (Int.cast : ℤ → ℚ)).rank ↪ Fin n))).gcd fun e => (T.submatrix e.1 e.2).det
    let h : Matrix (Fin n) (Fin n) ℤ → ℝ := fun T =>
      Real.log (1 + (T.map (Int.cast : ℤ → ℝ))ᵀ * T.map (Int.cast : ℤ → ℝ)).det / 2
    (n : ℝ) * Real.log m / 240018 ≤
        ∑ p ∈ m.primeFactors, max 0 ((∑ x, N (p ^ m.factorization p) (F x)) / (120009 * m) -
          (∑ x, ∑ y, N (p ^ m.factorization p) (D x y)) / (m : ℝ) ^ 2) ∧
      (∑ x, ∑ y, Real.log (d (D x y) : ℝ)) / (m : ℝ) ^ 2 = (m - 1) / (2 * m) * n * Real.log m ∧
      (∑ x, h (F x)) / m ≤ n * Real.log m ∧
      (∑ x, ∑ y, ((D x y).map (Int.cast : ℤ → ℚ)).rank : ℝ) / (m : ℝ) ^ 2 = (m - 1) / (2 * m) * n

end B0091.Statements
