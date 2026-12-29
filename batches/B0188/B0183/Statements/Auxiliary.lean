module

public import B0176.Statements.Main
public import B0183.ProP.Approximation

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter Topology

universe u v w

namespace Statements

def AttainedDenominator : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Type w) [Group H] [Fintype H] (f : H →* G),
    Function.Injective f →
    (∀ U : OpenNormalSubgroup G, Function.Injective ((QuotientGroup.mk' U.toSubgroup).comp f) →
      normalizedRank (subgroupSum R f) U = 1 / (Fintype.card H : ℝ)) ∧
    (∀ c : SeparatingChain G, ∀ᶠ n in atTop,
      normalizedRank (subgroupSum R f) (c.subgroup n) = 1 / (Fintype.card H : ℝ)) ∧
    RankLimit (subgroupSum R f) (1 / (Fintype.card H : ℝ))

def FreeRankLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w) [Countable X], FreeProPBasis p G X →
      ∀ {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b),
        ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d

end Statements

end B0183

namespace B0183.Statements

universe u v

def PositiveCharacteristicApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [CharP R p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b),
      Antitone (normalizedRank A) ∧ RankLimit A (⨆ U, normalizedRank A U)

end B0183.Statements

namespace B0183.Statements

universe u v w

def QuotientRankSpecialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    (k : Type w) [Field k] [CharP k p] (φ : R →+* k)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ {a b : ℕ} (A : Mat (completedGroupAlgebra G R) a b)
      (U V : OpenNormalSubgroup G), U ≤ V →
        let _ := finite_groupQuotient V
        let _ := Fintype.ofFinite (GroupQuotient V)
        let M := Matrix.of fun (i : Fin a × GroupQuotient V) (j : Fin b × GroupQuotient V) =>
          φ ((quotientEvaluation R V (A i.1 j.1)).coeff (i.2 * j.2⁻¹))
        (M.rank : ℝ) / V.toSubgroup.index ≤ normalizedRank (A.map (toLocalization G R)) U

end B0183.Statements

namespace B0183.Statements

universe u v

def ProcyclicApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    FreeProPBasis p G Unit → ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
      RankLimit A (innerRank A) ∧ QuotientRankBound A (innerRank A)

end B0183.Statements

namespace B0183.Statements

universe u v w

def RankOneApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w), FreeProPBasis p G X →
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c), innerRank A ≤ 1 →
        QuotientRankLimit A (innerRank A) ∧ QuotientRankBound A (innerRank A)

end B0183.Statements

namespace B0183.Statements

universe u v w

def PrincipalFreeApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w), FreeProPBasis p G X →
      ∀ {a c : ℕ}, (∀ A : Mat (completedGroupAlgebra G R) a c,
        QuotientRankLimit (A.map (toLocalization G R)) (innerRank A) ∧
        QuotientRankBound (A.map (toLocalization G R)) (innerRank A)) ∧
      ∀ A : Mat (LocalizedGroupAlgebra G R) a c,
        QuotientRankLimit A (innerRank A) ∧ QuotientRankBound A (innerRank A)

def FiniteDimensionalApproximation : Prop :=
  ∀ (k : Type u) [Field k] (X : Type w) [Finite X] {a c : ℕ}
    (A : Mat (Series k X) a c) (ε : ℝ), 0 < ε →
    ∃ (m n : ℕ) (ψ : Series k X →+* Mat k m m), 0 < m ∧
      (∀ s, ψ (Series.C s) = s • 1) ∧
      (∀ f, (∀ w : List X, w.length < n → f.coeff w = 0) → ψ f = 0) ∧
      ((innerRank A : ℝ) - ε) * m <
        (Matrix.of fun (i : Fin a × Fin m) (j : Fin c × Fin m) =>
          ψ (A i.1 j.1) i.2 j.2).rank

open scoped Classical in
def MagnusApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w) (b : FreeProPBasis p G X),
      ∃ e : completedGroupAlgebra G R ≃+* Series R X,
        (∀ s, e (algebraMap R _ s) = Series.C s) ∧
        (∀ x, e (groupElement R (b.generators x)) =
          1 + (⟨fun w => if w = [x] then 1 else 0⟩ : Series R X)) ∧
        ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
          (∃ (s : R), s ≠ 0 ∧ ∃ B : Mat (completedGroupAlgebra G R) a c,
            s • A = B.map (toLocalization G R)) ∧
          ∀ (s : R), s ≠ 0 → ∀ B : Mat (completedGroupAlgebra G R) a c,
            s • A = B.map (toLocalization G R) →
            let F := (B.map e).map (Series.map (algebraMap R (FractionRing R)))
            InnerRankByFiniteSubalphabets F (innerRank F) ∧
              QuotientRankLimit A (innerRank F) ∧ QuotientRankBound A (innerRank F)

end B0183.Statements

namespace B0183.Statements

universe u v w

def NoetherianFreeApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (IsLocalRing.ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ (X : Type w), FreeProPBasis p G X →
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
        ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d

end B0183.Statements
