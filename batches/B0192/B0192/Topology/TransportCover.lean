module

public import B0192.Topology.PathTransport

public section

namespace B0192.PathTransport

open Topology Set

universe u v

variable {X : Type u} [TopologicalSpace X] {B : Type v} (D : PathTransport X B)

theorem exists_trivialization {U : Set X} [SimplyConnectedSpace U] (o : U) :
    ∃ f : U → Equiv.Perm B, ∀ x y : U, ∀ p : Path x.val y.val, (∀ t, p t ∈ U) →
      ∀ b, D.act (.mk p) (f x b) = f y b := by
  let r (x : U) := PathConnectedSpace.somePath o x
  let a (x : U) := Path.Homotopic.Quotient.mk ((r x).map continuous_subtype_val)
  let f (x : U) : Equiv.Perm B :=
    ⟨D.act (a x), D.act (a x).symm, D.act_symm (a x), D.symm_act (a x)⟩
  refine ⟨f, fun x y p hp b => ?_⟩
  let q : Path x y :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  have he : (a x).trans (.mk p) = a y := by
    have hh := Subsingleton.elim (Path.Homotopic.Quotient.mk ((r x).trans q))
      (Path.Homotopic.Quotient.mk (r y))
    have hm := congrArg (fun z => Path.Homotopic.Quotient.map z
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))) hh
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans, Path.Homotopic.Quotient.mk_trans] at hm
    exact hm
  change D.act (.mk p) (D.act (a x) b) = D.act (a y) b
  rw [← D.trans, he]

theorem evenlyCovered [LocallyPathConnectedSpace X] [TopologicalSpace B] [DiscreteTopology B]
    {U : Set X} (hu : IsOpen U) [SimplyConnectedSpace U] (o : U) :
    IsEvenlyCovered D.projection o.val B := by
  obtain ⟨f, hf⟩ := D.exists_trivialization o
  let V := D.projection ⁻¹' U
  let a (z : V) : U := ⟨z.val.base, z.2⟩
  let b (z : V) := (f (a z)).symm z.val.value
  let c (u : U × B) : V := ⟨⟨u.1.val, f u.1 u.2⟩, u.1.2⟩
  have ha : Continuous a :=
    (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := by
    apply continuous_def.mpr
    intro W _
    let S := {z : D.TotalSpace | ∃ h : z ∈ V, b ⟨z, h⟩ ∈ W}
    have hs : IsOpen S := by
      intro z hz
      obtain ⟨h, hw⟩ := hz
      refine ⟨U, hu, h, fun y p hp => ?_⟩
      have hy : y ∈ U := p.target ▸ hp 1
      refine ⟨hy, ?_⟩
      change (f ⟨y, hy⟩).symm (D.act (.mk p) z.value) ∈ W
      have hh := hf (a ⟨z, h⟩) ⟨y, hy⟩ p hp (b ⟨z, h⟩)
      change (f (a ⟨z, h⟩)).symm z.value ∈ W at hw
      unfold b at hh
      rw [Equiv.apply_symm_apply] at hh
      rwa [hh, Equiv.symm_apply_apply]
    have he : b ⁻¹' W = Subtype.val ⁻¹' S := by
      ext z
      exact ⟨fun h => ⟨z.2, h⟩, fun ⟨_, h⟩ => h⟩
    rw [he]
    exact hs.preimage continuous_subtype_val
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    apply continuous_def.mpr
    intro W hw
    apply isOpen_prod_iff.mpr
    intro x b h
    obtain ⟨O, ho, hx, hr⟩ := hw _ h
    let A := pathComponentIn (O ∩ U) x.val
    refine ⟨Subtype.val ⁻¹' A, {b}, ((ho.inter hu).pathComponentIn _).preimage
      continuous_subtype_val, isOpen_discrete _, mem_pathComponentIn_self ⟨hx, x.2⟩, rfl, ?_⟩
    rintro ⟨y, b'⟩ ⟨hy, hb'⟩
    have heq : b' = b := hb'
    subst b'
    obtain ⟨p, hp⟩ := show JoinedIn (O ∩ U) x.val y.val from hy
    change (⟨y.val, f y b⟩ : D.TotalSpace) ∈ W
    rw [← hf x y p (fun t => (hp t).2)]
    exact hr _ p (fun t => (hp t).1)
  refine ⟨inferInstance, U, o.2, hu, hu.preimage D.continuous_projection,
    { toFun := fun z => (a z, b z)
      invFun := c
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ha.prodMk hb
      continuous_invFun := hc }, fun _ => rfl⟩
  · rintro ⟨⟨x, d⟩, h⟩
    apply Subtype.ext
    change TotalSpace.mk x (f ⟨x, h⟩ ((f ⟨x, h⟩).symm d)) = _
    rw [Equiv.apply_symm_apply]
  rintro ⟨x, d⟩
  exact Prod.ext rfl ((f x).symm_apply_apply d)

theorem isCoveringMap [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U) :
    IsCoveringMap D.projection := by
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  intro x
  obtain ⟨U, hx, hu, hU⟩ := h x
  let _ := hU
  exact (D.evenlyCovered hu ⟨x, hx⟩).to_isEvenlyCovered_preimage

end B0192.PathTransport
