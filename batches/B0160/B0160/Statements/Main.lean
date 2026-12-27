module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0160.Statements

universe u v w w'

noncomputable def logImage {R : Type*} [CommRing R] {m n : Type*} [Fintype n]
    (T : Matrix m n R) : ℝ :=
  Real.log (Nat.card (LinearMap.range T.mulVecLin))

/-- R0389 Maps from a finite abelian group to matrices over a finite commutative ring in which the
  order is a unit have mean logarithmic image size at most 25 times that of their additivity
  defects, with a pointwise form, so that for abelian groups the inequality of R0210 holds at primes
  not dividing the order with 25 in place of 120009 and without valuation term, and no constant
  works when the order is not a unit: for every finite abelian group A and every finite commutative
  ring S, with ℓ(T) = log |T(S^n)| for an m × n matrix T over S, if |A| is a unit in S, then for all
  finite index sets m and n and every map F from A to the m × n matrices over S,
  |A|²·ℓ(F(a)) ≤ 24·Σ_{x, y ∈ A} ℓ(F(x + y) − F(x) − F(y)) +
  |A|·Σ_{x ∈ A} ℓ(F(x + a) − F(x) − F(a)) for every a ∈ A and
  |A|·Σ_{x ∈ A} ℓ(F(x)) ≤ 25·Σ_{x, y ∈ A} ℓ(F(x + y) − F(x) − F(y)), and if |A| is not a unit in
  S, then some map F from A to the 1 × 1 matrices over S has
  C·Σ_{x, y ∈ A} ℓ(F(x + y) − F(x) − F(y)) < |A|·Σ_{x ∈ A} ℓ(F(x)) for every real number C -/
def AverageImageFiniteAbelian : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Fintype A] (S : Type v) [CommRing S] [Finite S],
    (IsUnit (Fintype.card A : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : A → Matrix m n S),
        (∀ a, (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
          24 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) +
            Fintype.card A * ∑ x, logImage (F (x + a) - F x - F a)) ∧
        (Fintype.card A : ℝ) * ∑ x, logImage (F x) ≤
          25 * ∑ x, ∑ y, logImage (F (x + y) - F x - F y)) ∧
    (¬ IsUnit (Fintype.card A : S) →
      ∃ F : A → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
        C * ∑ x, ∑ y, logImage (F (x + y) - F x - F y) <
          (Fintype.card A : ℝ) * ∑ x, logImage (F x))

/-- R0390 Maps from a finite group to matrices over a finite commutative ring in which the order is
  a unit have mean logarithmic image size at most 153 times that of their additivity defects, so
  that the inequality of R0210 holds at primes not dividing the order with 153 in place of 120009
  and without valuation term, and no constant works when the order of the abelianization is not a
  unit: for every finite group G and every finite commutative ring S, with ℓ(T) = log |T(S^n)| for
  an m × n matrix T over S, if |G| is a unit in S, then
  |G|·Σ_{x ∈ G} ℓ(F(x)) ≤ 153·Σ_{x, y ∈ G} ℓ(F(xy) − F(x) − F(y)) for all finite index sets m and n
  and every map F from G to the m × n matrices over S, and if |G/[G,G]| is not a unit in S, then
  some map F from G to the 1 × 1 matrices over S has
  C·Σ_{x, y ∈ G} ℓ(F(xy) − F(x) − F(y)) < |G|·Σ_{x ∈ G} ℓ(F(x)) for every real number C -/
def AverageImageFiniteGroups : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (S : Type v) [CommRing S] [Finite S],
    (IsUnit (Fintype.card G : S) →
      ∀ (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : G → Matrix m n S),
        (Fintype.card G : ℝ) * ∑ x, logImage (F x) ≤
          153 * ∑ x, ∑ y, logImage (F (x * y) - F x - F y)) ∧
    (¬ IsUnit (Nat.card (Group.Abelianization G) : S) →
      ∃ F : G → Matrix (Fin 1) (Fin 1) S, ∀ C : ℝ,
        C * ∑ x, ∑ y, logImage (F (x * y) - F x - F y) < (Fintype.card G : ℝ) * ∑ x, logImage (F x))

/-- R0391 Near-additive maps from a group to matrices over a finite commutative ring have
  logarithmic image size at most 25·r at elements whose order is a unit in the ring: for every
  group G, every finite commutative ring S, all finite index sets m and n, every map F from G to the
  m × n matrices over S and every real number r with ℓ(F(xy) − F(x) − F(y)) ≤ r for all x, y ∈ G,
  where ℓ(T) = log |T(S^n)|, ℓ(F(x)) ≤ 25·r for every x ∈ G and every positive integer k with
  x^k = 1 and k a unit in S -/
def UniformImageFiniteOrder : Prop :=
  ∀ (G : Type u) [Group G] (S : Type v) [CommRing S] [Finite S]
    (m : Type w) (n : Type w') [Fintype m] [Fintype n] (F : G → Matrix m n S) (r : ℝ),
    (∀ x y, logImage (F (x * y) - F x - F y) ≤ r) →
      ∀ (x : G) (k : ℕ), 0 < k → x ^ k = 1 → IsUnit (k : S) → logImage (F x) ≤ 25 * r

/-- R0392 Maps from a finite group to linear maps over a field in which the order is nonzero have
  average rank at most 219 times the average rank of their additivity defects, extending R0075 with
  219 in place of 120009: for every finite group G, every field k in which |G| is nonzero, all
  finite-dimensional vector spaces V and W over k and every map F from G to the k-linear maps V → W,
  |G|·Σ_{x ∈ G} rank F(x) ≤ 219·Σ_{x, y ∈ G} rank(F(xy) − F(x) − F(y)) -/
def AverageRankFiniteGroups : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k : Type v) [Field k], (Fintype.card G : k) ≠ 0 →
    ∀ (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (W : Type w') [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : G → V →ₗ[k] W),
      Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
        219 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y))

end B0160.Statements
