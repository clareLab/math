module

public import B0183.ProP.IntegralApproximation
public import B0183.ProP.MixedCharacteristicBound

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter Topology

universe u v w

def FreeRankLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G)
    (X : Type w) [Countable X] (b : FreeProPBasis p G X) {a c : ℕ} (F : Mat (Series R X) a c)
    (ch : SeparatingChain G) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      (innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) : ℝ) - ε ≤
        normalizedRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
          (toLocalization G R)) (ch.subgroup n)

theorem natCast_mem_maximalIdeal (p : ℕ) {R : Type u} [CommRing R] [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) p] : (p : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem integralFreeRankLimit_of (h : FreeRankLowerBound.{u, v, w}) :
    IntegralFreeRankLimit.{u, v, w} := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X _ b a c A
  have hp := natCast_mem_maximalIdeal p (R := R)
  obtain ⟨F, hF, hbound⟩ := quotientRankBound_of_series hp hG b A
  refine ⟨innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))), fun ch => ?_,
    hbound⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => Eventually.of_forall fun n =>
    (hbound _).trans_lt hr⟩
  filter_upwards [h p R hp G hG X b F ch _ (half_pos (sub_pos.mpr hr))] with n hn
  rw [← hF]
  linarith

theorem freeRankLimit_of (h : FreeRankLowerBound.{u, v, w}) :
    Statements.FreeRankLimit.{u, v, w} :=
  freeRankLimit_of_integral (integralFreeRankLimit_of h)

end B0183
