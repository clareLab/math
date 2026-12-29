module

public import B0188.LinearAlgebra.ElementaryDivisors
public import B0188.ProP.Homology
public import B0176.Statements.Main
public import Mathlib.Data.Matrix.Block

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188.Statements

universe u v

def VirtualApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP (IsLocalRing.ResidueField R) p] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → TorsionFreeGroup G → VirtuallyFreeByPadicIntegers p G →
    ∀ {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b),
      ∃ d : ℕ, RankLimit A d ∧ (FreeByPadicIntegers p G → QuotientRankBound A d)

end B0188.Statements

namespace B0188

open Filter Topology IsLocalRing Matrix

universe u v w

def normalizedCongruenceRank {R : Type u} [CommRing R] [IsLocalRing R]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {a c : ℕ} (s : R) (A : Mat (completedGroupAlgebra G R) a c) (h : ℕ)
    (U : OpenNormalSubgroup G) : ℝ :=
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  let M := Matrix.of fun (i : Fin a × GroupQuotient U) (j : Fin c × GroupQuotient U) =>
    (quotientEvaluation R U (A i.1 j.1)).coeff (i.2 * j.2⁻¹)
  let L := Submodule.span (ResidueField R)
    {z | ∃ x, residue R ∘ x = z ∧ ∃ y, M *ᵥ x = s ^ h • y}
  ((Fintype.card (Fin c × GroupQuotient U) - Module.finrank (ResidueField R) L : ℕ) : ℝ) /
    U.toSubgroup.index

namespace Statements

def FreeCongruenceRanks : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsPrincipalIdealRing R] [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
    (s : R), s ≠ 0 → s ∈ maximalIdeal R → (∀ a ∈ maximalIdeal R, s ∣ a) →
    ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G], IsProPGroup p G → ∀ (X : Type w) [Countable X], FreeProPBasis p G X →
      ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
        ∃ d : ℕ → ℕ, Monotone d ∧ (∀ᶠ h in atTop, d h = innerRank A) ∧
          ∀ h (ch : SeparatingChain G),
            Tendsto (fun n => normalizedCongruenceRank s A h (ch.subgroup n)) atTop (𝓝 (d h : ℝ))

end Statements

end B0188

namespace B0188

open Filter Topology IsLocalRing

universe u v w

def integralQuotientMatrix {R : Type u} [CommRing R]
    {G : Type v} [Group G] [TopologicalSpace G] {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) (U : OpenNormalSubgroup G) :
    Matrix (Fin a × GroupQuotient U) (Fin c × GroupQuotient U) R :=
  Matrix.of fun i j => (quotientEvaluation R U (A i.1 j.1)).coeff (i.2 * j.2⁻¹)

variable {R : Type u} [CommRing R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ}

def quotientImageLength (s : R) (A : Mat (completedGroupAlgebra G R) a c)
    (h : ℕ) (U : OpenNormalSubgroup G) : ℕ∞ :=
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  reducedImageLength s (integralQuotientMatrix A U) h

def ElementaryExponentLimit (s : R) (A : Mat (completedGroupAlgebra G R) a c)
    (q : ℕ) (e : Multiset ℕ) : Prop :=
  ∃ E : OpenNormalSubgroup G → Multiset ℕ,
    (∀ U, let _ := finite_groupQuotient U
          let _ := Fintype.ofFinite (GroupQuotient U)
          HasElementaryExponents s (integralQuotientMatrix A U) (E U)) ∧
    ∀ ch : SeparatingChain G,
      (∀ h, Tendsto (fun n => ((quotientImageLength s A h (ch.subgroup n)).toNat : ℝ) /
        (ch.subgroup n).toSubgroup.index) atTop (𝓝 ((truncatedLength e h : ℝ) / q))) ∧
      (∀ h, Tendsto (fun n => ((E (ch.subgroup n)).count h : ℝ) /
        (ch.subgroup n).toSubgroup.index) atTop (𝓝 ((e.count h : ℝ) / q))) ∧
      ∀ H, (∀ i ∈ e, i < H) →
        Tendsto (fun n => (exponentTail (E (ch.subgroup n)) H : ℝ) /
          (ch.subgroup n).toSubgroup.index) atTop (𝓝 0)

namespace Statements

def FreeElementaryDivisors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
    (s : R), Irreducible s → ∀ (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    ∀ (X : Type w) [Countable X], FreeProPBasis p G X →
      ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
        ∃ e : Multiset ℕ, e.card = innerRank A ∧ ElementaryExponentLimit s A 1 e

end Statements

end B0188

namespace B0188.Statements

open IsLocalRing

universe u v w

def FreeOvergroupElementaryDivisors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharP (ResidueField R) p]
    (s : R), Irreducible s → ∀ (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → IsProPGroup p H →
    ∀ (X : Type w), FreeProPBasis p H X →
      ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
        ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / H.index) ∧
          ElementaryExponentLimit s A H.index e

end B0188.Statements

namespace B0188

open Filter Topology IsLocalRing

universe u v w z

def HomologyAndBlockLimits (R : Type u) [CommRing R] [IsDomain R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (q : ℕ) : Prop :=
  (∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
    (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
    ∃ r : ℕ, ∀ ch : SeparatingChain G,
      Tendsto (fun n => normalizedHomology A B (ch.subgroup n)) atTop (𝓝 ((r : ℝ) / q))) ∧
  ∀ (T : Type z) [Ring T] (d : ℕ), 0 < d →
    ∀ (f : T →+* Mat (LocalizedGroupAlgebra G R) d d) {a b : ℕ} (P : Mat T a b),
      ∃ r : ℕ, ∀ ch : SeparatingChain G,
        Tendsto (fun n => normalizedRank (blockMatrix f P) (ch.subgroup n) / d)
          atTop (𝓝 ((r : ℝ) / (d * (q : ℝ))))

namespace Statements

def FreeOvergroupHomology : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → IsProPGroup p H →
    ∀ (X : Type w), FreeProPBasis p H X → HomologyAndBlockLimits.{u, v, z} R G H.index

def PositiveCharacteristicHomology : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [CharP R p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G →
    ∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
      (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
      Monotone (normalizedHomology A B) ∧ ∀ ch : SeparatingChain G,
        Tendsto (fun n => normalizedHomology A B (ch.subgroup n)) atTop
          (𝓝 (b - (⨆ U, normalizedRank A U) - (⨆ U, normalizedRank B U)))

def FreeHomology : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ (X : Type w), FreeProPBasis p G X →
      HomologyAndBlockLimits.{u, v, z} R G 1 ∧
        ∀ [IsPrincipalIdealRing R] [IsAdicComplete (maximalIdeal R) R],
          IsSylvesterDomain (completedGroupAlgebra G R)

end Statements

end B0188

namespace B0188.Statements

universe v

def PadicKernelGenerators : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → ∀ f : G →* Multiplicative ℤ_[p],
    Continuous f → ∀ g, f g = Multiplicative.ofAdd 1 →
    ∃ t : Multiplicative ℤ_[p] →* G, Continuous t ∧ Function.LeftInverse f t ∧
      t (Multiplicative.ofAdd 1) = g ∧
      (∃ e : f.ker × Multiplicative ℤ_[p] ≃ₜ G, ∀ x, e x = x.1.val * t x.2) ∧
      ∃ (T : Finset G) (x : T → ℕ → f.ker),
        (∀ i n, (x i (n + 1)).val = g * (x i n).val * g⁻¹ * (x i n).val⁻¹) ∧
        (Subgroup.closure (Set.range fun z : T × ℕ => (x z.1 z.2).val)).topologicalClosure =
          f.ker ∧ ∀ U : OpenNormalSubgroup f.ker, {z : T × ℕ | x z.1 z.2 ∉ U}.Finite

end B0188.Statements

namespace B0188

open Matrix

variable {S : Type*} [Ring S] {a b c d : ℕ}

def triangularMatrix (A : Mat S a b) (B : Mat S a d) (D : Mat S c d) :
    Mat S (a + c) (b + d) :=
  (fromBlocks A B 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def IsSylvesterMatrixRank {S : Type*} [Ring S] (r : ∀ {a b : ℕ}, Mat S a b → ℝ) : Prop :=
  (∀ {a b : ℕ} (A : Mat S a b), 0 ≤ r A) ∧
  (∀ a b, r (0 : Mat S a b) = 0) ∧
  (∀ a, r (1 : Mat S a a) = a) ∧
  (∀ {a b c : ℕ} (A : Mat S a b) (B : Mat S b c), r (A * B) ≤ min (r A) (r B)) ∧
  (∀ {a b c d : ℕ} (A : Mat S a b) (D : Mat S c d),
    r (triangularMatrix A 0 D) = r A + r D) ∧
  (∀ {a b c d : ℕ} (A : Mat S a b) (B : Mat S a d) (D : Mat S c d),
    r A + r D ≤ r (triangularMatrix A B D))

end B0188

namespace B0188.Statements

open Filter Topology IsLocalRing

universe u v w

def FreeSylvesterRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [CharP (ResidueField R) p]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G], IsProPGroup p G → ∀ (X : Type w), FreeProPBasis p G X →
    (Nonempty (SeparatingChain G) ↔ Countable X) ∧
    (Countable X → ∃ r : ∀ {m n : ℕ}, Mat (LocalizedGroupAlgebra G R) m n → ℕ,
      IsSylvesterMatrixRank (S := LocalizedGroupAlgebra G R) (fun {_ _} A => r A) ∧
      ∀ {m n : ℕ} (A : Mat (LocalizedGroupAlgebra G R) m n),
        (⨆ U, normalizedRank A U) = (r A : ℝ) ∧
          Tendsto (normalizedRank A) atBot (𝓝 (r A : ℝ)))

end B0188.Statements
