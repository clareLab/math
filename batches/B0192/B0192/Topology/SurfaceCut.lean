module

public import B0192.Topology.AmalgamDivision
public import B0192.Topology.NonseparatingSurface
public import B0192.Topology.VertexInjection

public section

namespace B0192

open FundamentalInclusion Set

universe u

variable {X K : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [DivisionRing K] {o b : X} {U V : Set X}

theorem NoncompactCoverCharacters.amalgam [Group.ResiduallyFinite (FundamentalGroup X o)]
    [IsMulFG (FundamentalGroup X o)] (hm : IsThreeManifold X) (hd : NoncompactCoverCharacters X)
    (ht : IsTorsionFreeGroup (FundamentalGroup X o))
    (ho : o ∈ U ∩ V) (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V) (pc : IsPathConnected (U ∩ V))
    [IsMulFG (FundamentalGroup ↥(U ∩ V) ⟨o, ho⟩)]
    (hc : ∀ a b : FundamentalGroup ↥(U ∩ V) ⟨o, ho⟩, a * b = b * a)
    (hi : Function.Injective (inclusion ho inter_subset_left))
    (hj : Function.Injective (inclusion ho inter_subset_right))
    (hU : HasLinnellDivisionRings K (FundamentalGroup U ⟨o, ho.1⟩))
    (hV : HasLinnellDivisionRings K (FundamentalGroup V ⟨o, ho.2⟩)) :
    HasLinnellDivisionRings K (FundamentalGroup X o) :=
  (vanKampen hm ho.1 ho.2 hu hv huv pu pv pc).hasLinnellDivisionRings ht hi hj hc
    (hd.infiniteIndex hm o) (hd.locallyIndicable hm o) hU hV

theorem NoncompactCoverCharacters.hnn (hm : IsThreeManifold X)
    (hd : NoncompactCoverCharacters X) (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V)
    (hn : ¬ JoinedIn (U ∩ V) b o)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V)
    (hi : Function.Injective (inclusion ho inter_subset_left))
    (hj : Function.Bijective (inclusion ho inter_subset_right))
    (hk : Function.Injective (inclusion hb inter_subset_left))
    (hl : Function.Injective (inclusion hb inter_subset_right))
    (hU : HasLinnellDivisionRings K (FundamentalGroup U ⟨o, ho.1⟩)) :
    Function.Injective (ambient ho.1) ∧ IsLocallyIndicable (FundamentalGroup X o) ∧
      HasLinnellDivisionRings K (FundamentalGroup X o) := by
  have he := injective_of_two_components hm ho hb hc huv hu hv pu pv hi hj hk hl
  exact ⟨he, hd.of_nonseparating_surface hm ho hb hn hc huv hu hv pu pv
    (range_le_of_surjective ho hj.2) (hU.of_equiv (MonoidHom.ofInjective he))⟩


end B0192
