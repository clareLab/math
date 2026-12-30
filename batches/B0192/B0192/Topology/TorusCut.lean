module

public import B0192.Topology.TorusNeighborhood
public import B0192.Topology.SurfaceCut

public section

namespace B0192

open Set FundamentalInclusion

universe u v

variable {X K : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [DivisionRing K] {U V : Set X}

theorem NoncompactCoverCharacters.separating_torus [CompactSpace X]
    (hm : IsThreeManifold X) (hd : NoncompactCoverCharacters X)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V) (e : ↥(U ∩ V) ≃ₜ Torus × ℝ)
    (a : ↥(U ∩ V)) [Group.ResiduallyFinite (FundamentalGroup X a.val)]
    (ht : IsTorsionFreeGroup (FundamentalGroup X a.val))
    (hi : Function.Injective (ambient a.2))
    (hU : HasLinnellDivisionRings K (FundamentalGroup U ⟨a.val, a.2.1⟩))
    (hV : HasLinnellDivisionRings K (FundamentalGroup V ⟨a.val, a.2.2⟩)) :
    ∀ x : X, HasLinnellDivisionRings K (FundamentalGroup X x) := by
  let _ := hm.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ := hm.fg_of_compact a.val
  let _ := torusNeighborhood_fg e a
  have hs : Function.Surjective (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
    fun y => ⟨(AddCircle.equivIco 1 0 y : ℝ), AddCircle.coe_equivIco⟩
  let _ := hs.pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  have pc : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  have hinj (S : Set X) (h : U ∩ V ⊆ S) : Function.Injective (inclusion a.2 h) := by
    intro g k he
    apply hi
    rw [← ambient_inclusion a.2 h g, ← ambient_inclusion a.2 h k, he]
  have hl := hd.amalgam hm ht a.2 huv hu hv pu pv pc (torusNeighborhood_comm e a)
    (hinj U inter_subset_left) (hinj V inter_subset_right) hU hV
  exact fun x => hl.of_equiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected a.val x)

theorem NoncompactCoverCharacters.nonseparating_product {Y : Type v}
    [TopologicalSpace Y] [PathConnectedSpace Y] (hm : IsThreeManifold X)
    (hd : NoncompactCoverCharacters X)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V) (pu : IsPathConnected U)
    (e : V ≃ₜ Y × ℝ) (h : ∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0)
    (hi : ∀ a : V, Function.Injective (ambient a.2))
    (x : U) (hU : HasLinnellDivisionRings K (FundamentalGroup U x)) :
    ∀ y : X, IsLocallyIndicable (FundamentalGroup X y) ∧
      HasLinnellDivisionRings K (FundamentalGroup X y) := by
  let _ := hm.locallyPathConnected
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ := isPathConnected_iff_pathConnectedSpace.mp pu
  have pv : IsPathConnected V :=
    isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  obtain ⟨o, b, ho, hb, hn, hc⟩ := two_sides e h
  have hk (z : X) (hz : z ∈ U ∩ V) : Function.Injective (inclusion hz inter_subset_left) := by
    intro g k he
    apply (punctured_inclusion e h hz).1
    apply hi ⟨z, hz.2⟩
    refine (ambient_inclusion hz inter_subset_right g).trans
      (Eq.trans ?_ (ambient_inclusion hz inter_subset_right k).symm)
    rw [← ambient_inclusion hz inter_subset_left g, ← ambient_inclusion hz inter_subset_left k, he]
  have hL := hU.of_equiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (⟨o, ho.1⟩ : U))
  obtain ⟨_, hl, he⟩ := hd.hnn hm ho hb hn hc huv hu hv pu pv (hk o ho)
    (punctured_inclusion e h ho) (hk b hb) (punctured_inclusion e h hb).1 hL
  intro y
  let d := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected o y
  exact ⟨isLocallyIndicable_of_injective d.symm.toMonoidHom d.symm.injective hl,
    he.of_equiv d⟩


end B0192
