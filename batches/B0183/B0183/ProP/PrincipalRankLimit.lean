module

public import B0183.ProP.FreeRankLowerBound
public import B0183.ProP.PrincipalExtension

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter IsLocalRing Series

universe u v w

def PrincipalRankLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hG : IsProPGroup p G) (X : Type w) [Countable X] (b : FreeProPBasis p G X)
    {a c : ℕ} (F : Mat (Series R X) a c),
    RankLimit ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R))
      (innerRank F)

def PrincipalQuotientLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (hG : IsProPGroup p G) (X : Type w) (b : FreeProPBasis p G X)
    {a c : ℕ} (F : Mat (Series R X) a c),
    QuotientRankLimit ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R))
      (innerRank F)

theorem freeRankLowerBound_iff_principalRankLimit :
    FreeRankLowerBound.{u, v, w} ↔ PrincipalRankLimit.{u, v, w} := by
  constructor
  · intro h p _ R _ _ _ _ _ hp G _ _ _ _ _ hG X _ b a c F ch
    have hr : innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) =
        innerRank F := innerRank_map_eq (K := FractionRing R) F
    refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
    · filter_upwards [h p R hp G hG X b F ch _ (half_pos (sub_pos.mpr hs))] with n hn
      rw [hr] at hn
      linarith
    · refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hs
      rw [← hr]
      by_cases hz : (p : R) = 0
      · exact normalizedRank_le_of_charP _ hp hG b hz F _
      · exact normalizedRank_le_of_mixed hp hG b hz F _
  · intro h p _ R _ _ _ _ _ hp G _ _ _ _ _ hG X _ b a c F ch ε hε
    obtain ⟨O, _, _, _, _, _, hO, M, he, hM⟩ := exists_principal_series hp hG b F
    rw [← he]
    filter_upwards [(tendsto_order.mp (h p O hO G hG X b M ch)).1 _ (sub_lt_self _ hε)]
      with n hn
    rw [← hM]
    exact hn.le

theorem freeRankLimit_of_principalRankLimit (h : PrincipalRankLimit.{u, v, w}) :
    Statements.FreeRankLimit.{u, v, w} :=
  freeRankLimit_of (freeRankLowerBound_iff_principalRankLimit.mpr h)

end B0183
