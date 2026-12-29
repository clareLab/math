module

public import B0183.ProP.SubgroupSum
public import B0183.Statements.Auxiliary

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter Topology

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type w} [Group H] [Fintype H]
  (R : Type v) [CommRing R] [IsDomain R] [IsTopologicalGroup G] [CompactSpace G]

theorem normalizedRank_subgroupSum (f : H →* G) (U : OpenNormalSubgroup G)
    (hU : Function.Injective ((QuotientGroup.mk' U.toSubgroup).comp f)) :
    normalizedRank (subgroupSum R f) U = 1 / (Fintype.card H : ℝ) := by
  have hr := quotientRank_subgroupSum R f U hU
  have hi : 0 < U.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    let _ := finite_groupQuotient U
    exact Nat.card_pos
  unfold normalizedRank
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hi.ne')
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := H)).ne')).mpr
  rw [one_mul]
  exact_mod_cast hr

theorem attainedDenominator : Statements.AttainedDenominator := by
  intro R _ _ G _ _ _ _ H _ _ f hf
  exact ⟨fun U hU => normalizedRank_subgroupSum R f U hU,
    fun c => eventually_normalizedRank_subgroupSum R f hf c,
    fun c => tendsto_normalizedRank_subgroupSum R f hf c⟩

end B0183
