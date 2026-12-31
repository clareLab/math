module

public import B0198.Moment.Cube.Conditions

@[expose] public section

namespace B0198.Moment.Means.Positions

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField Filter Topology

def ActivePositionUniqueness : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ), 7 ≤ k → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ (a : SquareClass D.F), ∀ θ ∈ representatives d 2 a,
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
    let Chosen := fun q : Σ fr : CubeFrame D, ActiveTuple fr.k D.F =>
      ∃ h : q.1.d = d, q.1.k = k ∧ q.1.X = X ∧ q.1.IsAdmissible q.2 ∧ q.1.twistAt q.2 = a ∧
        q.1.IsFirstEligible (q.1.strictLabel 2 q.2 (h ▸ θ))
    ∀ q q', Chosen q → Chosen q' → q = q'

def InteriorEndpointMass : Prop :=
  ∀ (D : Datum) (k : ℕ), 7 ≤ k →
    Tendsto (fun X : ℕ => mass Set.univ (fun a : SquareClass D.F => ∃ p ∈ largePrimes D X a,
      ∃ i : ℕ, 0 < i ∧ i < k ∧ cellLevel X (cellOf X p) =
        bOf X ^ (0.35 : ℝ) + i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k) X) atTop (𝓝 0)

def ActivePositionExistence : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ), 7 ≤ k → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ (a : SquareClass D.F), Req D k X a → ∀ θ ∈ representatives d 2 a,
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
    (∀ p ∈ largePrimes D X a, ∀ i : ℕ, 0 < i → i < k →
      cellLevel X (cellOf X p) ≠ bOf X ^ (0.35 : ℝ) +
        i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k) →
    ∃ q : Σ fr : CubeFrame D, ActiveTuple fr.k D.F, ∃ h : q.1.d = d, q.1.k = k ∧ q.1.X = X ∧
      q.1.IsAdmissible q.2 ∧ q.1.twistAt q.2 = a ∧
      q.1.IsFirstEligible (q.1.strictLabel 2 q.2 (h ▸ θ))

def LocalClassFromCharacters : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (a a' : SquareClass F),
    (∀ p : PrimeIdeal F, (∀ g ∈ decomposition L (.inl p),
      quadraticCharacter L a g = quadraticCharacter L a' g) →
        localClass (p.adicCompletion F) a = localClass (p.adicCompletion F) a') ∧
    ∀ v : InfinitePlace F, (∀ g ∈ decomposition L (.inr v),
      quadraticCharacter L a g = quadraticCharacter L a' g) →
        localClass v.Completion a = localClass v.Completion a'

end B0198.Moment.Means.Positions
