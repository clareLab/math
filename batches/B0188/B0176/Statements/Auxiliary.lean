module

public import B0176.Statements.Main

@[expose] public section

noncomputable section

namespace B0176

open Filter Topology

universe u v w z

namespace Statements

open scoped Classical in
def PrincipalSeries : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] (K : Type v) [Field K]
    [Algebra B K] [IsFractionRing B K] (X : Type w),
    let d := (if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)
    PrincipalSeriesProperties K (Series B X) id d ∧
      PrincipalSeriesProperties K (Series.degreewiseFinite B X) Subtype.val d ∧
      ∀ {a b : ℕ} (A : Mat (Series.degreewiseFinite B X) a b),
        innerRank A = innerRank (A.map (Series.mapDegreewiseFinite (algebraMap B K)))

def SeriesBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] (f : k →+* K) (X : Type w) {a b : ℕ},
    (∀ A : Mat (Series k X) a b, innerRank A = innerRank (A.map (Series.map f))) ∧
      ∀ A : Mat (Series.degreewiseFinite k X) a b,
        innerRank A = innerRank (A.map (Series.mapDegreewiseFinite f))

def ValuationCriterion : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    ∀ (X : Type w) [Nonempty X] [Countable X],
      let P := InterpolationOver Γ ℕ ∧ NestedBallsCondition v
      ValuationRingProperties v X P ∧ ((∀ r, FinitelyGeneratedInterpolation v r) ↔ P) ∧
        (FinitelyGeneratedInterpolation v 1 ∧ FinitelyGeneratedInterpolation v 2 ↔ P)

def SphericalCriterion : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    IsSphericallyComplete v → ∀ (X : Type w) [Nonempty X],
      ValuationRingProperties v X (InterpolationOver Γ (ℕ ⊕ X))

def RealCriterion : Prop :=
  ∀ (K : Type u) [Field K] (Γ : AddSubgroup ℝ) [Nontrivial Γ] (v : AddValuation K (WithTop Γ)),
    (∀ γ : Γ, ∃ x, v x = γ) → ∀ (X : Type w) [Nonempty X],
      let P := ((∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) ∨ Γ = ⊤) ∧
        BoundedBallChainsIntersect v
      ValuationRingProperties v X P ∧ (IsRightCoherent (Series (integer v) X) ↔ P) ∧
        (IsRightCoherent (Series (integer v) X)ᵐᵒᵖ ↔ P) ∧
        (P → HasFreeRightKernels (Series (integer v) X) ∧
          HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ)

def SmallWitness : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    ¬ (InterpolationOver Γ ℕ ∧ NestedBallsCondition v) →
    ∃ (r : ℕ) (C : Mat (PowerSeries (integer v)) (r + 1) (2 * r + 1))
      (A : Mat (PowerSeries (integer v)) (2 * r + 1) (2 * r + 1)),
      (r = 1 ∨ r = 2) ∧ C * A = 0 ∧ ∀ (X : Type w) (x : X),
        2 * r + 1 < innerRank (C.map (Series.ofPowerSeries x)) +
          innerRank (A.map (Series.ofPowerSeries x)) ∧
        innerRank ((A.map (Series.ofPowerSeries x)).map (Series.map (Subtype.val : integer v → K)))
          ≤ r ∧
        ¬ FlatKernel (C.map (Series.ofPowerSeries x))

def RationalExample : Prop :=
  ∀ (K : Type u) [Field K] (v : AddValuation K (WithTop ℚ)) (t : integer v) (α : ℝ)
    (r s : ℕ → ℝ) (f g : PowerSeries (integer v)),
    v (t : K) = 1 → Irrational α → 0 < α → α < 1 → Antitone r → Antitone s →
    Tendsto r atTop (𝓝 α) → Tendsto s atTop (𝓝 (1 - α)) →
    (∀ n, ∃ q : ℚ, v ((PowerSeries.coeff n f : integer v) : K) = q ∧ (q : ℝ) = r n) →
    (∀ n, ∃ q : ℚ, v ((PowerSeries.coeff n g : integer v) : K) = q ∧ (q : ℝ) = s n) →
    ∃ h : PowerSeries (integer v), PowerSeries.C t * h = f * g ∧ ∀ (X : Type w) (x : X),
      let ι := Series.ofPowerSeries (B := integer v) x
      let A : Mat (Series (integer v) X) 2 2 := !![ι (PowerSeries.C t), ι f; ι g, ι h]
      let y : Mat (Series (integer v) X) 2 1 := !![-ι f; ι (PowerSeries.C t)]
      innerRank A = 2 ∧ y ≠ 0 ∧ A * y = 0 ∧
        innerRank (A.map (Series.map (Subtype.val : integer v → K))) = 1

def LexExample : Prop :=
  ∀ (k : Type u) [Field k],
    let v := HahnSeries.addVal (ℤ ×ₗ ℤ) k
    ¬ WeakDimensionLETwo (PowerSeries (integer v)) ∧ ¬ IsRightCoherent (PowerSeries (integer v)) ∧
      ¬ IsSylvesterDomain (PowerSeries (integer v))

def HahnCounterexample : Prop :=
  ∀ (k : Type u) [Field k] (U : Ultrafilter ℕ), (∀ n : ℕ, ({n} : Set ℕ) ∉ U) →
    let v := HahnSeries.addVal (Filter.Germ (U : Filter ℕ) ℤ) k
    IsRightCoherent (integer v) ∧ HasWeakGlobalDimension (integer v) 1 ∧
      HasWeakGlobalDimension (PowerSeries (integer v)) 2 ∧
      ¬ IsRightCoherent (PowerSeries (integer v)) ∧ ∀ (X : Type w) [Nonempty X] [Countable X],
        HasWeakGlobalDimension (Series (integer v) X) 2 ∧
          IsSylvesterDomain (Series (integer v) X) ∧ InnerRanksPreserved v X ∧
          ¬ IsRightCoherent (Series (integer v) X) ∧ ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ

def HigherRankIncoherence : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) (a c : K), a ≠ 0 → 0 < v c → (∀ n : ℕ, n • v c < v a) →
    ¬ IsRightCoherent (PowerSeries (integer v)) ∧ ∀ (X : Type w) [Nonempty X],
      ¬ IsRightCoherent (Series (integer v) X) ∧ ¬ IsRightCoherent (Series (integer v) X)ᵐᵒᵖ

def BoundedCriterion : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    BoundedBallChainsIntersect v →
      (∀ (X : Type w) [Nonempty X],
        ValuationRingProperties v X (InterpolationOver Γ (ℕ ⊕ X))) ∧
      ((∀ r, FinitelyGeneratedInterpolation v r) ↔ InterpolationOver Γ ℕ) ∧
      (FinitelyGeneratedInterpolation v 1 ∧ FinitelyGeneratedInterpolation v 2 ↔
        InterpolationOver Γ ℕ)

end Statements

end B0176
