module

public import B0188.ProP.CosetDescent
public import B0188.ProP.FreeHomology
public import B0188.ProP.OvergroupElementaryDivisors
public import B0188.ProP.ResidualSylvester

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing

universe u v w

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (hG : IsProPGroup p G) (hf : TopologicallyGeneratedByFiniteSet G)
  (ht : TorsionFreeGroup G) (hv : VirtuallyFreeByPadicIntegers p G)
  (hr : ResidualVirtualRank.{u, v})

include hG hf ht hv hr in
theorem residualSylvester_of_residualVirtualRank (k : Type u) [Field k] [CharP k p] :
    IsSylvesterDomain (completedGroupAlgebra G k) ∧
    ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c),
      Tendsto (integralRank A) atBot (𝓝 (innerRank A : ℝ)) ∧
      ∀ U, integralRank A U ≤ innerRank A := by
  let ch := (IsProPGroup.separatingChain_of_finite_generation hG hf).some
  have ha : HasIntegralApproximation G k := hr p G hG hf ht hv k
  refine ⟨HasIntegralApproximation.isSylvesterDomain ch ha, ?_⟩
  intro a c A
  refine ⟨HasIntegralApproximation.tendsto_atBot ch ha A, fun U => ?_⟩
  exact (normalizedRank_le_innerRank _ _).trans
    (Nat.cast_le.mpr (innerRank_map_le (toLocalization G k).toRingHom A))

variable {R : Type u} [CommRing R] [IsDomain R]

include hG hf ht hv hr in
theorem virtualHomology_of_residualVirtualRank [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] : HomologyAndBlockLimits.{u, v, w} R G 1 := by
  apply homologyAndBlockLimits_of_rankLimit Nat.zero_lt_one
  intro a c A
  obtain ⟨d, hl, _⟩ := rankLimit_of_residual_approximation hG (natCast_mem_maximalIdeal p)
    (hr p G hG hf ht hv) A
  exact ⟨d, by simpa using hl⟩

include hG hf ht hv hr in
theorem virtualElementaryDivisors_of_residualVirtualRank [IsDiscreteValuationRing R]
    [CharP (ResidueField R) p] (s : R) (hs : Irreducible s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) (e.card : ℝ) ∧
      ElementaryExponentLimit s A 1 e := by
  have ha : HasIntegralApproximation G (ResidueField R) := hr p G hG hf ht hv (ResidueField R)
  obtain ⟨m, hl, hu⟩ := rankLimit_of_residue ha (IsDiscreteValuationRing.not_a_field R) A
  obtain ⟨e, he, he'⟩ := exists_elementaryExponentLimit s hs A ha m hl hu
  exact ⟨e, by rwa [he], he'⟩

variable (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
  (hh : IsProPGroup p H) (hgen : TopologicallyGeneratedByFiniteSet H)
  (hb : FreeByPadicIntegers p H) (ha : ResidualFreeByPadicRank.{u, v})

include ho hh hgen hb ha in
theorem overgroupElementaryDivisors_of_residualFreeByPadicRank [IsDiscreteValuationRing R]
    [CharP (ResidueField R) p] (s : R) (hs : Irreducible s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / H.index) ∧
      ElementaryExponentLimit s A H.index e :=
  elementaryExponentLimit_overgroup H ho s hs A (ha p H hh hgen hb (ResidueField R))

include ho hh hgen hb ha in
theorem overgroupHomology_of_residualFreeByPadicRank [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] : HomologyAndBlockLimits.{u, v, w} R G H.index := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  apply homologyAndBlockLimits_of_rankLimit
  · rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  exact fun {_ _} A => rankLimit_freeByPadic_overgroup ha H ho hh hgen hb A

end B0188
