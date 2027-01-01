module

public import B0199.Statements.Realizations
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import B0199.Cohomology.Maps

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open FiniteGaloisModule in
def LocalEulerCharacteristicFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (n : ℕ) (X Y : FiniteGaloisModule F L) (e : X.M →+ Y.M →+ ZMod (p ^ n)),
    (∀ (g : Gal(L/F)) x y, e (g • x) (g • y) = PadicInt.toZModPow n (cyclotomicP p L g) * e x y) →
    (∀ x, (∀ y, e x y = 0) → x = 0) → (∀ y, (∀ x, e x y = 0) → y = 0) →
    ∀ q : PrimeIdeal F, Nat.card (X.H1 (decomposition L (.inl q))) =
      Nat.card (X.invariants (decomposition L (.inl q))) *
        Nat.card (Y.invariants (decomposition L (.inl q))) *
        Ideal.absNorm (q.maxPowDividing (Ideal.span {(Nat.card X.M : 𝓞 F)}))

open FiniteGaloisModule in
def UnramifiedOrthogonalFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (n : ℕ) (X Y : FiniteGaloisModule F L) (e : X.M →+ Y.M →+ ZMod (p ^ n)),
    (∀ (g : Gal(L/F)) x y, e (g • x) (g • y) = PadicInt.toZModPow n (cyclotomicP p L g) * e x y) →
    (∀ x, (∀ y, e x y = 0) → x = 0) → (∀ y, (∀ x, e x y = 0) → y = 0) →
    ∀ q : PrimeIdeal F, (p : 𝓞 F) ∉ q.asIdeal →
    (∀ g ∈ (primeAbove L q).inertia Gal(L/F), ∀ x : X.M, g • x = x) →
    (∀ g ∈ (primeAbove L q).inertia Gal(L/F), ∀ y : Y.M, g • y = y) →
    X.orthogonalClasses p n Y e (.inl q) (X.unramifiedClasses q) = Y.unramifiedClasses q

section Local

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

def LocalTorsionFiniteP (A : CyclicRealization p F L) : Prop :=
  ∀ (q : PrimeIdeal F) (ψ : decomposition L (.inl q) →* Multiplicative (ZMod p)),
    IsLocallyConstant ψ → ∀ x, (∀ d, A.twistAt (.inl q) ψ d x = x) → x = 0

end Local

section Lie

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

open scoped Classical in
def kummerTrace (A : CyclicRealization p F L) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p))
    (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) : ℚ_[p] :=
  if h : ∀ (d : decomposition L v) x,
      f (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d x) =
        localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d (f x) then
    if hK : ∀ c ∈ A.twistKummer v ψ, h1MapP p _ _ f h c ∈ A.twistKummer v ψ then
      LinearMap.trace ℚ_[p] _ ((h1MapP p _ _ f h).restrict hK)
    else 0
  else 0

open scoped Classical in
def LieComparisonP (A : CyclicRealization p F L) : Prop :=
  ∀ ψ : ∀ q : PrimeIdeal F, decomposition L (.inl q) →* Multiplicative (ZMod p),
    (∀ q, IsLocallyConstant (ψ q)) → ∀ (a : A.Endomorphisms) (k : ℕ),
      ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal, kummerTrace A (.inl q) (ψ q)
          (tensorMap p (A.endAction a) * zetaOp p (2 * A.dimension) ^ k) =
        ((Algebra.trace ℚ F (LinearMap.trace F _ (A.lie a)) : ℚ) : ℚ_[p]) *
          Matrix.trace (companionP p ^ k)

def LieComparisonInfinityP (A : CyclicRealization p F L) : Prop :=
  ∀ c : InfinitePlace F → Gal(L/F), (∀ v, c v ∈ decomposition L (.inr v) ∧ c v * c v = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c v) →
    ∀ a : A.Endomorphisms, ∑ v, (2 : ℚ_[p])⁻¹ *
        LinearMap.trace ℚ_[p] _ (A.endAction a * (1 + A.rep (c v))) =
      ((Algebra.trace ℚ F (LinearMap.trace F _ (A.lie a)) : ℚ) : ℚ_[p])

end Lie

end B0199.Cyclic
