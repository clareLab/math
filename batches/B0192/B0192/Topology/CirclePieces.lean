module

public import B0192.Topology.ProductPieces

public section

namespace B0192

open FundamentalInclusion Set

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

theorem fundamentalGroup_map_injective_of_homeomorph (e : X ≃ₜ Y) (x : X) :
    Function.Injective (FundamentalGroup.map ⟨e, e.continuous⟩ x) := by
  intro g h he
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective h.asHom
  have hh := congrArg FundamentalGroup.toPath he
  change g.asHom.map _ = h.asHom.map _ at hh
  rw [← hp, ← hq, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map] at hh
  have hm := (Path.Homotopic.Quotient.exact hh).map (⟨e.symm, e.symm.continuous⟩ : C(Y, X))
  have hr (r : Path x x) :
      ((r.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = r := by
    apply Path.ext
    exact funext fun t => e.symm_apply_apply _
  have hn := hm.pathCast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm
  change (((p.map e.continuous).map e.symm.continuous).cast _ _).Homotopic
    (((q.map e.continuous).map e.symm.continuous).cast _ _) at hn
  rw [hr p, hr q] at hn
  have ht := Path.Homotopic.Quotient.eq.mpr hn
  rw [hp, hq] at ht
  exact congrArg FundamentalGroup.fromPath ht

theorem embeds_of_circle_product {S : Type u} [TopologicalSpace S]
    (e : X ≃ₜ S × AddCircle (1 : ℝ)) (x : X)
    [IsFreeGroup (FundamentalGroup S (e x).1)] :
    EmbedsInProductOfFreeGroups (FundamentalGroup X x) := by
  let G := FundamentalGroup S (e x).1
  let H := FundamentalGroup (AddCircle (1 : ℝ)) (e x).2
  let j := IsFreeGroup.toFreeGroup G
  let k := AddCircle.windingNumberIso (e x).2
  let f : H ≃* FreeGroup (ULift.{u} Unit) := k.trans FreeGroup.mulEquivIntOfUnique.symm
  let d := (productEquiv (e x).1 (e x).2).symm
  let p := FundamentalGroup.map ⟨e, e.continuous⟩ x
  let q := j.toMonoidHom.prodMap f.toMonoidHom
  have hq : Function.Injective q := fun a b h =>
    Prod.ext (j.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  exact ⟨IsFreeGroup.Generators G, ULift.{u} Unit, q.comp (d.toMonoidHom.comp p),
    hq.comp (d.injective.comp (fundamentalGroup_map_injective_of_homeomorph e x))⟩

variable {U V : Set X} {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]

theorem separating_torus_circle_products (hm : IsThreeManifold X) (huv : U ∪ V = univ)
    (hu : IsOpen U) (hv : IsOpen V) (pu : IsPathConnected U) (pv : IsPathConnected V)
    (e : ↥(U ∩ V) ≃ₜ Torus × ℝ) (a : ↥(U ∩ V))
    (hi : Function.Injective (inclusion a.2 inter_subset_left))
    (hj : Function.Injective (inclusion a.2 inter_subset_right))
    (l : U ≃ₜ S × AddCircle (1 : ℝ)) (r : V ≃ₜ T × AddCircle (1 : ℝ))
    [IsFreeGroup (FundamentalGroup S (l ⟨a.val, a.2.1⟩).1)]
    [IsFreeGroup (FundamentalGroup T (r ⟨a.val, a.2.2⟩).1)]
    (x : X) (K : Type u) [DivisionRing K] :
    HasLinnellDivisionRings K (FundamentalGroup X x) := by
  have hs : Function.Surjective (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
    fun y => ⟨(AddCircle.equivIco 1 0 y : ℝ), AddCircle.coe_equivIco⟩
  let _ := hs.pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  have pc : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace
  have h := separating_abelian_intersection hm huv hu hv pu pv pc a
    (torusNeighborhood_comm e a) hi hj (embeds_of_circle_product l _)
    (embeds_of_circle_product r _) x
  exact (virtualIndicability_and_linnell_of_hughesFree K
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (h ⊤))).2

theorem nonseparating_torus_circle_product (hm : IsThreeManifold X) (huv : U ∪ V = univ)
    (hu : IsOpen U) (hv : IsOpen V) (pu : IsPathConnected U) (e : V ≃ₜ Torus × ℝ)
    (h : ∀ a : V, a.val ∈ U ↔ (e a).2 ≠ 0)
    (hi : ∀ a : ↥(U ∩ V), Function.Injective (inclusion a.2 inter_subset_left))
    (l : U ≃ₜ S × AddCircle (1 : ℝ)) (a : U) [IsFreeGroup (FundamentalGroup S (l a).1)]
    (x : X) (K : Type u) [DivisionRing K] :
    HasLinnellDivisionRings K (FundamentalGroup X x) := by
  have hs : Function.Surjective (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
    fun y => ⟨(AddCircle.equivIco 1 0 y : ℝ), AddCircle.coe_equivIco⟩
  let _ := hs.pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  have he := nonseparating_abelian_intersection hm huv hu hv pu e h
    (torusNeighborhood_comm e) hi a (embeds_of_circle_product l a) x
  exact (virtualIndicability_and_linnell_of_hughesFree K
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (he ⊤))).2


end B0192
