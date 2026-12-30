module

public import B0192.Topology.TorusCut

public section

namespace B0192

open FundamentalInclusion Set

universe u v

theorem IndicableNoncompactCovers.characters {X : Type u} [TopologicalSpace X] [T2Space X]
    (hd : IndicableNoncompactCovers X) (hm : IsThreeManifold X) : NoncompactCoverCharacters X := by
  intro E _ _ p hp hnc e hn A ha hc ht hs
  let _ := t2Space_of_covering hp
  have he := hm.of_localHomeomorph hp.isLocalHomeomorph
  exact (surjective_character_iff he ha hc ht hs).mp
    (hd E p hp hnc e hn (he.fg_of_compact_surjective ha hc hs))

theorem abelianIntersectionDivision : AbelianIntersectionDivision.{u} := by
  intro X _ _ _ _ hm hd U V hu hv huv pu pv pc a hf ht hr hc hcomm hi K _ hU hV x
  let _ := hm.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : Group.ResiduallyFinite (FundamentalGroup X a.val) :=
    Group.residuallyFinite_iff_exists_finiteIndex.mpr hr
  have hinj (S : Set X) (h : U ∩ V ⊆ S) : Function.Injective (inclusion a.2 h) := by
    intro g k he
    apply hi
    change ambient a.2 g = ambient a.2 k
    rw [← ambient_inclusion a.2 h g, ← ambient_inclusion a.2 h k, he]
  have hl := (hd.characters hm).amalgam hm ht a.2 huv hu hv pu pv pc hcomm
    (hinj U inter_subset_left) (hinj V inter_subset_right) hU hV
  exact hl.of_equiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected a.val x)

theorem nonseparatingDivision : NonseparatingDivision.{u, v} := by
  intro X _ _ _ _ hm hd U V hu hv huv pu Y _ _ e h hi K _ x hU
  exact (hd.characters hm).nonseparating_product hm huv hu hv pu e h hi x hU


end B0192
