module

public import B0176.Series.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Germ.OrderedMonoid
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section

noncomputable section

namespace B0176

open Filter Topology

universe u v w z

abbrev Mat (S : Type u) (m n : ℕ) := Matrix (Fin m) (Fin n) S

section Rings

variable {S : Type u} [Ring S]

def innerRank {m n : ℕ} (A : Mat S m n) : ℕ :=
  sInf {r : ℕ | ∃ (P : Mat S m r) (Q : Mat S r n), A = P * Q}

variable (S) in
def IsSylvesterDomain : Prop :=
  Nontrivial S ∧ ∀ {a b c : ℕ} (P : Mat S a b) (Q : Mat S b c), P * Q = 0 →
    innerRank P + innerRank Q ≤ b

def FlatColumnSpace {a b : ℕ} (A : Mat S a b) : Prop :=
  ∀ (m n : ℕ) (Z : Mat S b m) (R : Mat S m n), A * Z * R = 0 →
    ∃ (l : ℕ) (U : Mat S b l) (D : Mat S l m), A * Z = A * U * D ∧ D * R = 0

def FlatKernel {a b : ℕ} (A : Mat S a b) : Prop :=
  ∀ (m n : ℕ) (Z : Mat S b m) (R : Mat S m n), A * Z = 0 → Z * R = 0 →
    ∃ (l : ℕ) (U : Mat S b l) (D : Mat S l m), A * U = 0 ∧ Z = U * D ∧ D * R = 0

variable (S) in
def WeakDimensionLEZero : Prop :=
  ∀ {a b : ℕ} (A : Mat S a b), ∃ D : Mat S b a, A * D * A = A

variable (S) in
def WeakDimensionLEOne : Prop :=
  ∀ {a b : ℕ} (A : Mat S a b), FlatColumnSpace A

variable (S) in
def WeakDimensionLETwo : Prop :=
  ∀ {a b : ℕ} (A : Mat S a b), FlatKernel A

variable (S) in
def HasWeakGlobalDimension (n : ℕ) : Prop :=
  (n = 0 ∧ WeakDimensionLEZero S) ∨ (n = 1 ∧ WeakDimensionLEOne S ∧ ¬ WeakDimensionLEZero S) ∨
    (n = 2 ∧ WeakDimensionLETwo S ∧ ¬ WeakDimensionLEOne S)

def SpansKernel {a b l : ℕ} (A : Mat S a b) (U : Mat S b l) : Prop :=
  A * U = 0 ∧ ∀ y : Mat S b 1, A * y = 0 → ∃ d : Mat S l 1, y = U * d

variable (S) in
def IsRightCoherent : Prop :=
  ∀ {a b : ℕ} (A : Mat S a b), ∃ (l : ℕ) (U : Mat S b l), SpansKernel A U

variable (S) in
def HasFreeRightKernels : Prop :=
  ∀ {a b : ℕ} (A : Mat S a b), ∃ (l : ℕ) (U : Mat S b l),
    SpansKernel A U ∧ ∀ d : Mat S l 1, U * d = 0 → d = 0

end Rings

def InnerRankByFiniteSubalphabets {K : Type v} [Field K] {X : Type w} {a b : ℕ}
    (P : Mat (Series K X) a b) (r : ℕ) : Prop :=
  innerRank P = r ∧ (∀ J : Finset X, innerRank (P.map (Series.restrict J)) ≤ r) ∧
    ∃ J : Finset X, innerRank (P.map (Series.restrict J)) = r

def PrincipalSeriesProperties {B : Type u} [CommRing B] (K : Type v) [Field K] [Algebra B K]
    {X : Type w} (S : Type z) [Ring S] (f : S → Series B X) (d : ℕ) : Prop :=
  IsSylvesterDomain S ∧ HasFreeRightKernels S ∧ HasFreeRightKernels Sᵐᵒᵖ ∧
    HasWeakGlobalDimension S d ∧ ∀ {a b : ℕ} (A : Mat S a b),
      InnerRankByFiniteSubalphabets ((A.map f).map (Series.map (algebraMap B K))) (innerRank A)

section Valuation

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

def integer (v : AddValuation K (WithTop Γ)) : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {x y} hx hy := by
    show 0 ≤ v (x * y)
    rw [v.map_mul]
    exact add_nonneg hx hy
  one_mem' := le_of_eq v.map_one.symm
  add_mem' {x y} hx hy := le_trans (le_min hx hy) (v.map_add x y)
  zero_mem' := by
    show 0 ≤ v 0
    rw [v.map_zero]
    exact le_top
  neg_mem' {x} hx := by
    show 0 ≤ v (-x)
    rw [v.map_neg]
    exact hx

def closedBall (v : AddValuation K (WithTop Γ)) (c : K) (r : Γ) : Set K :=
  {x | (r : WithTop Γ) ≤ v (x - c)}

variable (Γ) in
def InterpolationOver (ι : Type w) : Prop :=
  ∀ α β : ι → Γ, (∀ i j, α i ≤ β j) → ∃ γ : Γ, (∀ i, α i ≤ γ) ∧ ∀ j, γ ≤ β j

def NestedBallsCondition (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ (c : ℕ → K) (ρ : ℕ → Γ), Antitone (fun n => closedBall v (c n) (ρ n)) →
    BddAbove (Set.range ρ) → (⋂ n, closedBall v (c n) (ρ n)) = ∅ →
    ∃ (D : AddSubgroup Γ) (η : Γ) (N : ℕ), (D : Set Γ).OrdConnected ∧
      (∀ n ≥ N, ρ n - η ∈ D) ∧ ∀ d ∈ D, ∃ n ≥ N, η + d ≤ ρ n

def FinitelyGeneratedInterpolation (v : AddValuation K (WithTop Γ)) (r : ℕ) : Prop :=
  ∀ ℓ u : ℕ → Fin r → K, (∀ j k, u j k ∈ integer v) →
    (∃ a : K, a ≠ 0 ∧ a ∈ integer v ∧ ∀ i k, a * ℓ i k ∈ integer v) →
    (∀ i j, (∑ k, ℓ i k * u j k) ∈ integer v) →
    ∃ (m : ℕ) (C : Fin m → Fin r → K), (∀ l k, C l k ∈ integer v) ∧
      (∀ i l, (∑ k, ℓ i k * C l k) ∈ integer v) ∧
      ∀ j, ∃ d : Fin m → K, (∀ l, d l ∈ integer v) ∧ ∀ k, u j k = ∑ l, C l k * d l

def IsSphericallyComplete (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ T : Set (K × Γ), IsChain (fun p q => closedBall v p.1 p.2 ⊆ closedBall v q.1 q.2) T →
    ∃ x, ∀ p ∈ T, x ∈ closedBall v p.1 p.2

def BoundedBallChainsIntersect (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ T : Set (K × Γ), IsChain (fun p q => closedBall v p.1 p.2 ⊆ closedBall v q.1 q.2) T →
    BddAbove (Prod.snd '' T) → ∃ x, ∀ p ∈ T, x ∈ closedBall v p.1 p.2

def InnerRanksPreserved (v : AddValuation K (WithTop Γ)) (X : Type w) : Prop :=
  ∀ {m n : ℕ} (A : Mat (Series (integer v) X) m n),
    innerRank A = innerRank (A.map (Series.map (Subtype.val : integer v → K)))

def ValuationRingProperties (v : AddValuation K (WithTop Γ)) (X : Type w) (P : Prop) : Prop :=
  (HasWeakGlobalDimension (Series (integer v) X) 2 ↔ P) ∧
    (IsSylvesterDomain (Series (integer v) X) ↔ P) ∧ (InnerRanksPreserved v X ↔ P) ∧
    (¬ P → ¬ WeakDimensionLETwo (Series (integer v) X))

end Valuation

namespace Statements

open scoped Classical in
/-- R0450 Free power series over a principal ideal domain: for every principal ideal domain B with
  fraction field K, every field embedding f : K → L and every set X, let S be either the ring B⟨⟨X⟩⟩
  of noncommutative formal power series in X or its subring of series with finitely many nonzero
  coefficients in each length; then S is a Sylvester domain, the right and the left kernel of every
  matrix over S are free modules of finite rank, the weak global dimension of S is the number of
  true conditions among "B is not a field" and "X is nonempty", every matrix P over S has the inner
  rank of P over K⟨⟨X⟩⟩, which is the maximum over finite J ⊆ X of the inner rank over K⟨⟨J⟩⟩ of the
  restriction of P to words in J, and coefficientwise extension along f preserves inner rank for the
  corresponding series ring over L -/
def PrincipalIdealDomainSeries : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] (K : Type v) [Field K]
    [Algebra B K] [IsFractionRing B K] (L : Type z) [Field L] (f : K →+* L) (X : Type w),
    let d := (if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)
    PrincipalSeriesProperties K (Series B X) id d ∧
      PrincipalSeriesProperties K (Series.degreewiseFinite B X) Subtype.val d ∧
      (∀ {a b : ℕ} (A : Mat (Series B X) a b),
        innerRank A = innerRank (A.map (Series.map (f.comp (algebraMap B K))))) ∧
      ∀ {a b : ℕ} (A : Mat (Series.degreewiseFinite B X) a b),
        innerRank A = innerRank (A.map (Series.mapDegreewiseFinite (f.comp (algebraMap B K))))

/-- R0451 Free power series over a valuation domain: write R⟨⟨X⟩⟩ for the ring of noncommutative
  formal power series over R with unrestricted support. Let K be a field with a surjective additive
  valuation v onto a nontrivial totally ordered abelian group Γ and valuation ring V, and let P be
  the condition that all sequences α_i, β_j in Γ with α_i ≤ β_j for all i, j admit γ ∈ Γ with α_i ≤
  γ ≤ β_j for all i, j, and that for every decreasing sequence of closed balls {x : v(x - c_n) ≥
  ρ_n} with empty intersection and thresholds ρ_n bounded above some tail of (ρ_n) is contained in
  and cofinal in a coset of a convex subgroup of Γ; (1) for every nonempty countable set X each of
  "V⟨⟨X⟩⟩ has weak global dimension 2", "V⟨⟨X⟩⟩ is a Sylvester domain" and "every matrix over V⟨⟨X⟩⟩
  has the same inner rank over V⟨⟨X⟩⟩ and over K⟨⟨X⟩⟩" is equivalent to P, and when P fails V⟨⟨X⟩⟩
  has weak global dimension greater than 2; (2) P holds if and only if for every r ∈ ℕ all sequences
  of rows ℓ_i ∈ K^r with a common nonzero denominator in V and of columns u_j ∈ V^r with ℓ_i u_j ∈ V
  for all i, j admit finitely many columns C_l ∈ V^r with ℓ_i C_l ∈ V for all i, l whose V-span
  contains every u_j, and if and only if this holds for r = 1 and r = 2; (3) when P fails there are
  r ∈ {1, 2} and matrices C of size (r + 1) × (2r + 1) and A of size (2r + 1) × (2r + 1) over V[[x]]
  with CA = 0 such that for every set X and every x ∈ X, after the embedding V[[x]] → V⟨⟨X⟩⟩ sending
  x to x, the inner ranks of C and A over V⟨⟨X⟩⟩ add up to more than 2r + 1, the inner rank of A
  over K⟨⟨X⟩⟩ is at most r and the right kernel of C over V⟨⟨X⟩⟩ is not a flat module; (4) for every
  nonempty set X let I_X be the condition that all pairs of families (α_i), (β_j) in Γ, each indexed
  by the disjoint union of ℕ and X, with α_i ≤ β_j for all i, j, admit γ ∈ Γ with α_i ≤ γ ≤ β_j for
  all i, j; when I_X fails, V⟨⟨X⟩⟩ has weak global dimension greater than 2 and the other two
  conditions of (1) fail, and when every chain of closed balls of K with thresholds bounded above
  has nonempty intersection, each of the three conditions of (1) is equivalent to I_X; (5) when Γ is
  a subgroup of ℝ, let Q mean that (Γ has a least positive element or Γ = ℝ) and every chain of
  closed balls in K with thresholds bounded above has nonempty intersection. For every nonempty set
  X, each of the three conditions of (1), right coherence and left coherence of V⟨⟨X⟩⟩ is equivalent
  to Q. If Q holds, the right and left kernels of every matrix over V⟨⟨X⟩⟩ are finite free. If Q
  fails, V⟨⟨X⟩⟩ has weak global dimension greater than 2 -/
def ValuationDomainSeries : Prop :=
  (∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    let P := InterpolationOver Γ ℕ ∧ NestedBallsCondition v
    (∀ (X : Type w) [Nonempty X] [Countable X], ValuationRingProperties v X P) ∧
      ((∀ r, FinitelyGeneratedInterpolation v r) ↔ P) ∧
      (FinitelyGeneratedInterpolation v 1 ∧ FinitelyGeneratedInterpolation v 2 ↔ P) ∧
      (¬ P → ∃ (r : ℕ) (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
        (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
        (r = 1 ∨ r = 2) ∧ C * A = 0 ∧ ∀ (X : Type w) (x : X),
          2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
            innerRank (A.map (Series.ofPowerSeries x)) ∧
          innerRank ((A.map (Series.ofPowerSeries x)).map
            (Series.map (Subtype.val : integer v → K))) ≤ r ∧
          ¬ FlatKernel (C.map (Series.ofPowerSeries x))) ∧
      (∀ (X : Type w) [Nonempty X], ¬ InterpolationOver Γ (ℕ ⊕ X) →
        ¬ WeakDimensionLETwo (Series (integer v) X) ∧
          ¬ IsSylvesterDomain (Series (integer v) X) ∧ ¬ InnerRanksPreserved v X) ∧
      (BoundedBallChainsIntersect v → ∀ (X : Type w) [Nonempty X],
        ValuationRingProperties v X (InterpolationOver Γ (ℕ ⊕ X)))) ∧
  ∀ (K : Type u) [Field K] (Γ : AddSubgroup ℝ) [Nontrivial Γ] (v : AddValuation K (WithTop Γ)),
    (∀ γ : Γ, ∃ x, v x = γ) → ∀ (X : Type w) [Nonempty X],
      let P := ((∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) ∨ Γ = ⊤) ∧
        BoundedBallChainsIntersect v
      ValuationRingProperties v X P ∧ (IsRightCoherent (Series (integer v) X) ↔ P) ∧
        (IsRightCoherent (Series (integer v) X)ᵐᵒᵖ ↔ P) ∧
        (P → HasFreeRightKernels (Series (integer v) X) ∧
          HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ)

/-- R0452 Weak syzygy identity without coherence over valuation domains: write R⟨⟨X⟩⟩ for the ring
  of noncommutative formal power series over R with unrestricted support. For every field K with an
  additive valuation v, valuation ring V, and all a ≠ 0 and c in K with v(c) > 0 and n · v(c) < v(a)
  for every natural number n, the power series ring V[[x]] is not coherent and for every nonempty
  set X the ring V⟨⟨X⟩⟩ is neither right nor left coherent; for every field k and every nonprincipal
  ultrafilter U on ℕ, with V the valuation ring of the Hahn series field K = k((t^Γ)) for the
  ultrapower Γ = ℤ^ℕ/U, V is coherent of weak global dimension 1, V[[x]] has weak global dimension 2
  and is not coherent, and for every nonempty countable set X the ring V⟨⟨X⟩⟩ has weak global
  dimension 2, is a Sylvester domain, has the same inner rank as K⟨⟨X⟩⟩ on every matrix over V⟨⟨X⟩⟩,
  and is neither right nor left coherent -/
def WeakDimensionWithoutCoherence : Prop :=
  (∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) (a c : K), a ≠ 0 → 0 < v c → (∀ n : ℕ, n • v c < v a) →
    ¬ IsRightCoherent (PowerSeries (integer v)) ∧ ∀ (X : Type w) [Nonempty X],
      ¬ IsRightCoherent (Series (integer v) X) ∧ ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ) ∧
  ∀ (k : Type u) [Field k] (U : Ultrafilter ℕ), (∀ n : ℕ, ({n} : Set ℕ) ∉ U) →
    let v := HahnSeries.addVal (Filter.Germ (U : Filter ℕ) ℤ) k
    IsRightCoherent (integer v) ∧ HasWeakGlobalDimension (integer v) 1 ∧
      HasWeakGlobalDimension (PowerSeries (integer v)) 2 ∧
      ¬ IsRightCoherent (PowerSeries (integer v)) ∧ ∀ (X : Type w) [Nonempty X] [Countable X],
        HasWeakGlobalDimension (Series (integer v) X) 2 ∧
          IsSylvesterDomain (Series (integer v) X) ∧ InnerRanksPreserved v X ∧
          ¬ IsRightCoherent (Series (integer v) X) ∧ ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ

end Statements

end B0176
