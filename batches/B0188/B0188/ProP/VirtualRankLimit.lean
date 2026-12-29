module

public import B0188.ProP.VirtualApproximation
public import B0188.ProP.VirtualConsequences

public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing

universe u v w

theorem residualVirtualRank : ResidualVirtualRank.{u, v} :=
  (residualVirtualRank_iff_cosetRankInequality residualFreeByPadicRank).mpr
    (cosetRankInequality_of_cosetBasis residualFreeByPadicRank
      (cosetBasis_of_restrictionComplex restrictionComplex))

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (hG : IsProPGroup p G) (hf : TopologicallyGeneratedByFiniteSet G)
  (ht : TorsionFreeGroup G) (hv : VirtuallyFreeByPadicIntegers p G)

include hG hf ht hv in
theorem residualSylvester_virtual (k : Type u) [Field k] [CharP k p] :
    IsSylvesterDomain (completedGroupAlgebra G k) ∧
    ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c),
      Tendsto (integralRank A) atBot (𝓝 (innerRank A : ℝ)) ∧
      ∀ U, integralRank A U ≤ innerRank A :=
  residualSylvester_of_residualVirtualRank hG hf ht hv residualVirtualRank k

variable {R : Type u} [CommRing R] [IsDomain R]

include hG hf ht hv in
theorem rankLimit_virtual [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d :=
  rankLimit_of_residual_approximation hG (natCast_mem_maximalIdeal p)
    (residualVirtualRank p G hG hf ht hv) A

include hG hf ht hv in
theorem elementaryExponentLimit_virtual [IsDiscreteValuationRing R] [CharP (ResidueField R) p]
    (s : R) (hs : Irreducible s) {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) (e.card : ℝ) ∧
      ElementaryExponentLimit s A 1 e :=
  virtualElementaryDivisors_of_residualVirtualRank hG hf ht hv residualVirtualRank s hs A

include hG hf ht hv in
theorem homologyAndBlockLimits_virtual [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] : HomologyAndBlockLimits.{u, v, w} R G 1 :=
  virtualHomology_of_residualVirtualRank hG hf ht hv residualVirtualRank

end B0188
