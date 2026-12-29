module

public import B0188.ProP.FreeByPadicRank
public import B0183.ProP.LocalApproximation
public import B0188.ProP.OvergroupElementaryDivisors
public import B0188.ProP.FreeHomology
public import B0188.ProP.ResidualSylvester

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing

universe u v w

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (hG : IsProPGroup p G) (hb : FreeByPadicIntegers p G)
  {R : Type u} [CommRing R] [IsDomain R]

include hG hb in
theorem rankLimit_freeByPadic [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d :=
  rankLimit_of_residual_approximation hG (natCast_mem_maximalIdeal p)
    (fun _ _ _ => integralApproximation_of_freeByPadic hG hb) A

include hG hb in
theorem elementaryExponentLimit_freeByPadic [IsDiscreteValuationRing R]
    [CharP (ResidueField R) p] (s : R) (hs : Irreducible s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) (e.card : ℝ) ∧
      ElementaryExponentLimit s A 1 e := by
  have ha : HasIntegralApproximation G (ResidueField R) :=
    integralApproximation_of_freeByPadic hG hb
  obtain ⟨m, hl, hu⟩ := rankLimit_of_residue ha (IsDiscreteValuationRing.not_a_field R) A
  obtain ⟨e, he, he'⟩ := exists_elementaryExponentLimit s hs A ha m hl hu
  exact ⟨e, by rwa [he], he'⟩

variable (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
  (hh : IsProPGroup p H) (hH : FreeByPadicIntegers p H)

include ho hh hH in
theorem rankLimit_of_open_freeByPadic [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A ((d : ℝ) / H.index) := by
  apply rankLimit_denominator H ho
  intro B
  obtain ⟨d, hl, _⟩ := rankLimit_freeByPadic hh hH (B.map (toLocalization H R))
  exact ⟨d, hl⟩

include ho hh hH in
theorem elementaryExponentLimit_of_open_freeByPadic [IsDiscreteValuationRing R]
    [CharP (ResidueField R) p] (s : R) (hs : Irreducible s) {a c : ℕ}
    (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / H.index) ∧
      ElementaryExponentLimit s A H.index e :=
  elementaryExponentLimit_overgroup H ho s hs A (integralApproximation_of_freeByPadic hh hH)

include ho hh hH in
theorem homologyAndBlockLimits_of_open_freeByPadic [IsLocalRing R] [IsNoetherianRing R]
    [CharP (ResidueField R) p] : HomologyAndBlockLimits.{u, v, w} R G H.index := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  apply homologyAndBlockLimits_of_rankLimit
  · rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  exact fun {_ _} A => rankLimit_of_open_freeByPadic H ho hh hH A

end B0188
