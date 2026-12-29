module

public import B0188.Statements.Auxiliary
public import B0183.ProP.ResidualApproximation
public import B0183.ProP.ScalarExtension

@[expose] public section

noncomputable section

namespace B0188

open B0176 B0183 Filter Topology IsLocalRing

universe v u w z

variable (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

def TorsionFreeVirtualExtension : Prop :=
  TopologicallyGeneratedByFiniteSet G ∧ TorsionFreeGroup G ∧ VirtuallyFreeByPadicIntegers p G

def FreeOrExtension : Prop :=
  (∃ X : Type w, Nonempty (FreeProPBasis p G X)) ∨
    FreeByPadicIntegers p G ∨ TorsionFreeVirtualExtension p G

def CountableFreeOrExtension : Prop :=
  (∃ (X : Type w) (_ : Countable X), Nonempty (FreeProPBasis p G X)) ∨
    FreeByPadicIntegers p G ∨ TorsionFreeVirtualExtension p G

variable (R : Type u) [CommRing R] [IsDomain R]

def RankLimits (H : Subgroup G) (q : ℕ) : Prop :=
  (∃ r : ∀ {a c : ℕ}, Mat (LocalizedGroupAlgebra G R) a c → ℝ,
    IsSylvesterMatrixRank @r ∧
    (∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
      (∃ d : ℕ, r A = (d : ℝ) / q) ∧ QuotientRankLimit A (r A) ∧
        (∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H → normalizedRank A U ≤ r A) ∧
        (A ≠ 0 → 1 / (q : ℝ) ≤ r A) ∧ r A ≤ innerRank A) ∧
    (∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
      (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
      Tendsto (normalizedHomology A B) atBot (𝓝 (b - r A - r B))) ∧
    (q = 1 → NoZeroDivisors (LocalizedGroupAlgebra G R) ∧
      ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
        innerRank A ≤ 1 → r A = innerRank A)) ∧
  (∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
    (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
    ∃ r : ℕ, Tendsto (normalizedHomology A B) atBot (𝓝 ((r : ℝ) / q))) ∧
  ∀ (T : Type z) [Ring T] (d : ℕ), 0 < d →
    ∀ (f : T →+* Mat (LocalizedGroupAlgebra G R) d d) {a b : ℕ} (P : Mat T a b),
      ∃ r : ℕ, Tendsto (fun U => normalizedRank (blockMatrix f P) U / d)
        atBot (𝓝 ((r : ℝ) / (d * (q : ℝ))))

def ElementaryLimits [IsDiscreteValuationRing R] (q : ℕ) (s : R) : Prop :=
  ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
    ∃! e : Multiset ℕ, QuotientRankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / q) ∧
      (∀ h, Tendsto (normalizedCongruenceRank s A h) atBot (𝓝 ((exponentCount e h : ℝ) / q))) ∧
      ∃ E : OpenNormalSubgroup G → Multiset ℕ,
        (∀ U, let _ := finite_groupQuotient U
              let _ := Fintype.ofFinite (GroupQuotient U)
              HasElementaryExponents s (integralQuotientMatrix A U) (E U)) ∧
        (∀ h, Tendsto (fun U => ((quotientImageLength s A h U).toNat : ℝ) /
          U.toSubgroup.index) atBot (𝓝 ((truncatedLength e h : ℝ) / q))) ∧
        (∀ h, Tendsto (fun U => ((E U).count h : ℝ) /
          U.toSubgroup.index) atBot (𝓝 ((e.count h : ℝ) / q))) ∧
        ∀ h, Tendsto (fun U => (exponentTail (E U) h : ℝ) / U.toSubgroup.index)
          atBot (𝓝 ((exponentTail e h : ℝ) / q))

def ResidualRankLimit [IsDiscreteValuationRing R] (s : R) : Prop :=
  ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
    Tendsto (normalizedCongruenceRank s A 1) atBot
      (𝓝 (innerRank (A.map (mapCoefficients G (residue R))) : ℝ))

namespace Statements

/-- R0496 Sylvester ranks for virtually free-by-ℤₚ groups and compact overgroups extending R0473:
  let p be prime, R a commutative domain in which p is a nonunit and H an open pro-p subgroup of a
  compact Hausdorff group G. Assume R is Noetherian or of characteristic p. Suppose H is free pro-p,
  free-by-ℤₚ or finitely generated torsion-free virtually free-by-ℤₚ, with a convergent free basis
  in the free case and countable convergent free bases for the free kernels. Put q = [G:H] and Λ =
  R[[G]] localized at the nonzero scalars. Under refinement of open normal subgroups U of G the
  normalized regular ranks of R0471 converge on matrices over Λ to a Sylvester matrix rank r in
  (1/q)ℕ bounding them above for U ⊆ H. It is at most the inner rank and at least 1/q on nonzero
  matrices. For q = 1, Λ has no zero divisors and r agrees with inner rank on matrices of inner rank
  at most one. For matrices A,B over Λ with AB = 0 and middle size b the middle homology dimension
  over Frac(R) in the regular representation of G/U, divided by [G:U], converges to b − r(A) − r(B)
  ∈ (1/q)ℕ. For every ring T, integer d > 0, unital homomorphism T → M_d(Λ) and matrix over T the
  normalized regular rank of its block expansion divided by d converges to a value in (1/(dq))ℕ. In
  characteristic p for arbitrary pro-p G the normalized homology dimension decreases weakly to b
  minus the two supremal normalized regular ranks -/
def RankApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R],
    (IsNoetherianRing R ∨ CharP R p) → ¬IsUnit (p : R) →
    ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G],
    (IsProPGroup p G → FreeOrExtension.{v,w} p G → RankLimits.{v,u,z} G R ⊤ 1) ∧
    (∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → IsProPGroup p H →
      FreeOrExtension.{v,w} p H → RankLimits.{v,u,z} G R H H.index) ∧
    ∀ [CharP R p], IsProPGroup p G →
      ∀ {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
        (B : Mat (LocalizedGroupAlgebra G R) b c), A * B = 0 →
        Monotone (normalizedHomology A B) ∧ Tendsto (normalizedHomology A B) atBot
          (𝓝 (b - (⨆ U, normalizedRank A U) - (⨆ U, normalizedRank B U)))

def FieldRankLimits (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (k : Type u) [Field k] : Prop :=
  IsSylvesterDomain (completedGroupAlgebra G k) ∧
    ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c),
      Tendsto (integralRank A) atBot (𝓝 (innerRank A : ℝ)) ∧
      ∀ U, integralRank A U ≤ innerRank A

/-- R0497 Inner rank in characteristic p beyond the free case of R0472: let p be prime and G a pro-p
  group admitting a continuous epimorphism onto ℤₚ with free pro-p kernel of arbitrary rank, or a
  finitely generated torsion-free pro-p group with an open subgroup admitting such an epimorphism
  whose kernel has a countable convergent free basis. In the first case the free basis is also
  convergent. For every field k of characteristic p, k[[G]] is a Sylvester domain and the normalized
  regular ranks of every matrix over it converge under refinement of open normal subgroups to its
  inner rank, which bounds them all above and is invariant under every field extension of k -/
def FieldApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], IsProPGroup p G →
    ((∃ f : G →* Multiplicative ℤ_[p], Continuous f ∧ Function.Surjective f ∧
      ∃ X : Type w, Nonempty (FreeProPBasis p f.ker X)) ∨ TorsionFreeVirtualExtension p G) →
    ∀ (k : Type u) [Field k] [CharP k p], FieldRankLimits G k ∧
      ∀ (L : Type z) [Field L] [CharP L p] (f : k →+* L)
        {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c),
        innerRank (A.map (mapCoefficients G f)) = innerRank A

/-- R0498 Elementary divisors in R0496: let p be prime, R a discrete valuation ring of residue
  characteristic p with uniformizer π and G,H,q as in R0496, requiring a countable convergent free
  basis when using the free pro-p case. For each matrix A over R[[G]] there is a unique finite
  multiset e of nonnegative integers with the following limits in the regular representations of G/U
  under refinement of open normal subgroups U, all quantities divided by [G:U]. The rank over
  Frac(R) tends to |e|/q. For every integer h ≥ 0 the codimension over the residue field of the
  reductions modulo π of integral solutions to Ax ≡ 0 modulo π^h tends to #{i ∈ e : i < h}/q, the
  image length modulo π^h to ∑_{i ∈ e} max(h − i,0)/q and the numbers of nonzero Smith diagonal
  entries of valuation h and of valuation at least h to #{i ∈ e : i = h}/q and #{i ∈ e : i ≥ h}/q
  respectively, counting multiplicities. For H = G the codimension limit at h = 1, the multiplicity
  of zero in e, is the inner rank of A modulo π. In the free pro-p case with H = G and R complete
  the rank limit |e| is the inner rank of A over R[[G]] -/
def ElementaryDivisorApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharP (ResidueField R) p] (s : R), Irreducible s →
    ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G],
      (IsProPGroup p G → CountableFreeOrExtension.{v,w} p G →
        ElementaryLimits G R 1 s ∧ ResidualRankLimit G R s) ∧
      (IsProPGroup p G → ∀ (X : Type w) [Countable X], FreeProPBasis p G X →
        ∀ [IsAdicComplete (maximalIdeal R) R] {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
          QuotientRankLimit (A.map (toLocalization G R)) (innerRank A)) ∧
      ∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → IsProPGroup p H →
        CountableFreeOrExtension.{v,w} p H → ElementaryLimits G R H.index s

/-- R0499 Transfer of rank and elementary divisor limits for compact groups extending R0475: let G
  be a compact topological group with a descending sequence of open normal subgroups intersecting
  trivially. For a field k suppose the normalized regular ranks of every matrix over k[[G]] converge
  to its inner rank along every such sequence. Then the conclusions of R0496 through the block
  expansion limit hold with H = G for every commutative domain embedding into k. If the hypothesis
  holds for all fields of characteristic p for a prime p, those conclusions hold for every
  commutative Noetherian domain in which p is a nonunit. For the same G and any discrete valuation
  ring R with residue field k of arbitrary characteristic, the hypothesis for k alone gives those
  conclusions over R and every subring of R. For each uniformizer π it also gives the conclusions
  of R0498 over R with H = G through the inner rank formula modulo π -/
def CompactTransfer : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    Nonempty (SeparatingChain G) →
    (∀ (p : ℕ) [Fact p.Prime], (∀ (k : Type u) [Field k] [CharP k p],
      HasIntegralApproximation G k) → ∀ (R : Type u) [CommRing R] [IsDomain R]
      [IsNoetherianRing R], ¬IsUnit (p : R) → RankLimits.{v,u,z} G R ⊤ 1) ∧
    (∀ (k : Type u) [Field k], HasIntegralApproximation G k →
      ∀ (R : Type u) [CommRing R] [IsDomain R] (f : R →+* k), Function.Injective f →
        RankLimits.{v,u,z} G R ⊤ 1) ∧
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      HasIntegralApproximation G (ResidueField R) →
        RankLimits.{v,u,z} G R ⊤ 1 ∧
        (∀ (S : Type u) [CommRing S] [IsDomain S] (f : S →+* R), Function.Injective f →
          RankLimits.{v,u,z} G S ⊤ 1) ∧
        ∀ s : R, Irreducible s → ElementaryLimits G R 1 s ∧ ResidualRankLimit G R s

end Statements

end B0188
