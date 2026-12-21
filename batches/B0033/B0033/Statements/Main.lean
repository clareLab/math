module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace B0033.Statements

universe u v w w'

/-- R0074 Near-additive maps from the integers to linear maps over a field of characteristic zero
  are within rank 20000·r of additive maps: for every field k of characteristic zero, all vector
  spaces L and M over k, every natural number r and every map f from the integers to the k-linear
  maps from L to M such that f(a + b) − f(a) − f(b) has rank, the dimension of its image, at most
  r for all integers a and b, the rank of f(j) − j·f(1) is at most 20000·r for every integer j -/
def NearAdditiveIntegers : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (L : Type v) [AddCommGroup L] [Module k L]
    (M : Type w) [AddCommGroup M] [Module k M] (r : ℕ) (f : ℤ → L →ₗ[k] M),
    (∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) →
      ∀ j : ℤ, (f j - j • f 1).rank ≤ ((20000 * r : ℕ) : Cardinal)

/-- R0075 Maps from a finite group to linear maps between finite-dimensional vector spaces over a
  field of characteristic zero have average rank at most 120009 times the average rank of their
  additivity defects: for every finite group G, every field k of characteristic zero, all
  finite-dimensional vector spaces V and W over k and every map F from G to the k-linear maps
  from V to W, |G| times the sum over x in G of the rank of F(x) is at most 120009 times the
  sum over all ordered pairs (x, y) of elements of G of the rank of F(xy) − F(x) − F(y) -/
def NearAdditiveFiniteGroups : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (k : Type v) [Field k] [CharZero k]
    (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W : Type w') [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : G → V →ₗ[k] W),
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      120009 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y))

end B0033.Statements
