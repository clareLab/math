module

public import B0192.LocallyIndicable.AbelianGluing
public import B0192.Topology.TorusCut

public section

namespace B0192

open FundamentalInclusion Set

universe u v

variable {X : Type u} [TopologicalSpace X] {U V : Set X}

theorem separating_abelian_intersection (hm : IsThreeManifold X)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V) (pu : IsPathConnected U)
    (pv : IsPathConnected V) (pc : IsPathConnected (U ∩ V)) (a : ↥(U ∩ V))
    (hc : ∀ x y : FundamentalGroup ↥(U ∩ V) a, x * y = y * x)
    (hi : Function.Injective (inclusion a.2 inter_subset_left))
    (hj : Function.Injective (inclusion a.2 inter_subset_right))
    (ha : EmbedsInProductOfFreeGroups (FundamentalGroup U ⟨a.val, a.2.1⟩))
    (hb : EmbedsInProductOfFreeGroups (FundamentalGroup V ⟨a.val, a.2.2⟩)) (x : X) :
    IsHereditarilyHughesFreeEmbeddable (FundamentalGroup X x) := by
  have hp : IsPathConnected (univ : Set X) := huv ▸ pu.union pv ⟨a.val, a.2⟩
  let _ := pathConnectedSpace_iff_univ.mpr hp
  have h := vanKampen hm a.2.1 a.2.2 hu hv huv pu pv pc
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected a.val x)
    (h.hereditarily_embeddable_of_abelian hi hj hc ha hb)

theorem nonseparating_abelian_intersection {Y : Type v} [TopologicalSpace Y]
    [PathConnectedSpace Y] (hm : IsThreeManifold X) (huv : U ∪ V = univ)
    (hu : IsOpen U) (hv : IsOpen V) (pu : IsPathConnected U)
    (e : V ≃ₜ Y × ℝ) (h : ∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0)
    (hc : ∀ a : V, ∀ g k : FundamentalGroup V a, g * k = k * g)
    (hi : ∀ a : ↥(U ∩ V), Function.Injective (inclusion a.2 inter_subset_left))
    (x : U) (ha : EmbedsInProductOfFreeGroups (FundamentalGroup U x)) (z : X) :
    IsHereditarilyHughesFreeEmbeddable (FundamentalGroup X z) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp pu
  have pv : IsPathConnected V :=
    isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  obtain ⟨o, b, ho, hb, hn, hd⟩ := two_sides e h
  have hp : IsPathConnected (univ : Set X) := huv ▸ pu.union pv ⟨o, ho⟩
  let _ := pathConnectedSpace_iff_univ.mpr hp
  have hj := punctured_inclusion e h ho
  have hk := punctured_inclusion e h hb
  have ht := injective_of_two_components hm ho hb hd huv hu hv pu pv
    (hi ⟨o, ho⟩) hj (hi ⟨b, hb⟩) hk.1
  obtain ⟨t, hT⟩ := hnn_of_open_cover hm ho hb hn hd huv hu hv pu pv
    (range_le_of_surjective ho hj.2)
  have he := ha.of_equiv
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (⟨o, ho.1⟩ : U)).trans
      (MonoidHom.ofInjective ht))
  have hl := hT.hereditarily_embeddable_of_abelian (ambient ho.1).range.subtype_injective
    he (ambient ho.2).range (commutative_image _ (hc _)) (fun _ _ h' => h'.2)
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected o z) hl


end B0192
