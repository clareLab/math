module

public import B0192.Topology.PathTransport

@[expose] public section

namespace B0192

open Topology Set unitInterval

universe u v

structure PathWeight (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] where
  weight : ∀ {x y : X}, Path x y → G

namespace PathWeight

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (w : PathWeight X G)

def IsExactOn (U : Set X) (f : U → G) : Prop :=
  ∀ x y : U, ∀ p : Path x.val y.val, (∀ t, p t ∈ U) → w.weight p * f x = f y

def IsFlatOn (U : Set X) : Prop :=
  ∀ ⦃x y : X⦄ (p : Path x y), (∀ t, p t ∈ U) →
    ∀ a b c, w.weight (p.subpath b c) * w.weight (p.subpath a b) = w.weight (p.subpath a c)

structure Bundle (w : PathWeight X G) where
  base : X
  value : G

instance topology : TopologicalSpace w.Bundle where
  IsOpen s := ∀ z ∈ s, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
    ∀ (y : X) (p : Path z.base y), (∀ t, p t ∈ U) → (⟨y, w.weight p * z.value⟩ : w.Bundle) ∈ s
  isOpen_univ := fun _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht z hz
    obtain ⟨U, hu, hx, hp⟩ := hs z hz.1
    obtain ⟨V, hv, hy, hq⟩ := ht z hz.2
    exact ⟨U ∩ V, hu.inter hv, ⟨hx, hy⟩, fun y p h =>
      ⟨hp y p (fun t => (h t).1), hq y p (fun t => (h t).2)⟩⟩
  isOpen_sUnion := by
    rintro S hS z ⟨s, hs, hz⟩
    obtain ⟨U, hu, hx, hp⟩ := hS s hs z hz
    exact ⟨U, hu, hx, fun y p h => ⟨s, hs, hp y p h⟩⟩

def projection (z : w.Bundle) := z.base

theorem continuous_projection : Continuous w.projection := by
  apply continuous_def.mpr
  intro U hu z hz
  exact ⟨U, hu, hz, fun y p h => show y ∈ U from p.target ▸ h 1⟩

theorem evenlyCovered [LocallyPathConnectedSpace X] [TopologicalSpace G] [DiscreteTopology G]
    {U : Set X} (hu : IsOpen U) (o : U) (f : U → G) (hf : w.IsExactOn U f) :
    IsEvenlyCovered w.projection o.val G := by
  let V := w.projection ⁻¹' U
  let a (z : V) : U := ⟨z.val.base, z.2⟩
  let b (z : V) := (f (a z))⁻¹ * z.val.value
  let c (u : U × G) : V := ⟨⟨u.1.val, f u.1 * u.2⟩, u.1.2⟩
  have ha : Continuous a :=
    (w.continuous_projection.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := by
    apply continuous_def.mpr
    intro W _
    let S := {z : w.Bundle | ∃ h : z ∈ V, b ⟨z, h⟩ ∈ W}
    have hs : IsOpen S := by
      intro z hz
      obtain ⟨h, hw⟩ := hz
      refine ⟨U, hu, h, fun y p hp => ?_⟩
      have hy : y ∈ U := p.target ▸ hp 1
      refine ⟨hy, ?_⟩
      change (f ⟨y, hy⟩)⁻¹ * (w.weight p * z.value) ∈ W
      rw [← hf (a ⟨z, h⟩) ⟨y, hy⟩ p hp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact hw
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
    intro x g h
    obtain ⟨O, ho, hx, hr⟩ := hw _ h
    refine ⟨Subtype.val ⁻¹' pathComponentIn (O ∩ U) x.val,
      {g}, ((ho.inter hu).pathComponentIn _).preimage continuous_subtype_val,
      isOpen_discrete _, mem_pathComponentIn_self ⟨hx, x.2⟩, rfl, ?_⟩
    rintro ⟨y, g'⟩ ⟨hy, hg⟩
    have he : g' = g := hg
    subst g'
    obtain ⟨p, hp⟩ := show JoinedIn (O ∩ U) x.val y.val from hy
    change (⟨y.val, f y * g⟩ : w.Bundle) ∈ W
    rw [← hf x y p (fun t => (hp t).2), mul_assoc]
    exact hr _ p (fun t => (hp t).1)
  refine ⟨inferInstance, U, o.2, hu, hu.preimage w.continuous_projection,
    { toFun := fun z => (a z, b z)
      invFun := c
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ha.prodMk hb
      continuous_invFun := hc }, fun _ => rfl⟩
  · rintro ⟨⟨x, d⟩, h⟩
    apply Subtype.ext
    change Bundle.mk x (f ⟨x, h⟩ * ((f ⟨x, h⟩)⁻¹ * d)) = _
    rw [mul_inv_cancel_left]
  rintro ⟨x, d⟩
  exact Prod.ext rfl (inv_mul_cancel_left (f x) d)

theorem isCoveringMap [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f, w.IsExactOn U f) :
    IsCoveringMap w.projection := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  intro x
  obtain ⟨U, hu, hx, f, hf⟩ := h x
  exact (w.evenlyCovered hu ⟨x, hx⟩ f hf).to_isEvenlyCovered_preimage

theorem continuous_lift {U : Set X} (hu : w.IsFlatOn U) {x y : X} (p : Path x y)
    (hp : ∀ t, p t ∈ U) (g : G) :
    Continuous (fun t : I => (⟨p t, w.weight (p.subpath 0 t) * g⟩ : w.Bundle)) := by
  apply continuous_def.mpr
  intro S hs
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨O, ho, hx, he⟩ := hs _ ht
  obtain ⟨V, hv, hc, hvt, hV⟩ :=
    exists_isOpen_ordConnected_mem_subset (ho.preimage p.continuous) (x := t) hx
  apply Filter.mem_of_superset (hv.mem_nhds hvt)
  intro s h
  have hh (r : I) : p.subpath t s r ∈ O := by
    have hr : p.subpath t s r ∈ range (p.subpath t s) := ⟨r, rfl⟩
    rw [Path.range_subpath] at hr
    obtain ⟨a, ha, heq⟩ := hr
    rw [← heq]
    exact hV (hc.uIcc_subset hvt h ha)
  have hz : (⟨p s, w.weight (p.subpath t s) * (w.weight (p.subpath 0 t) * g)⟩ :
      w.Bundle) ∈ S := he _ _ hh
  rw [← mul_assoc, hu p hp] at hz
  exact hz

theorem weight_cast {x y x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    w.weight (p.cast hx hy) = w.weight p := by
  subst x' y'
  rfl

def point (x : X) (g : G) : w.projection ⁻¹' {x} := ⟨⟨x, g⟩, rfl⟩

theorem monodromy (hc : IsCoveringMap w.projection) {U : Set X} (hu : w.IsFlatOn U)
    {o : X} (p : Path o o) (hp : ∀ t, p t ∈ U) (g : G) :
    hc.monodromy (.mk p) (w.point o g) = w.point o (w.weight p * g) := by
  let γ : C(I, w.Bundle) :=
    ⟨fun t => ⟨p t, w.weight (p.subpath 0 t) * g⟩, w.continuous_lift hu p hp g⟩
  have h₀ : γ 0 = (w.point o g).val := by
    have he := hu p hp 0 0 0
    have h : w.weight (p.subpath 0 0) = 1 := mul_right_cancel (he.trans (one_mul _).symm)
    change Bundle.mk (p 0) (w.weight (p.subpath 0 0) * g) = _
    rw [h, one_mul, p.source]
    rfl
  apply Subtype.ext
  refine (hc.monodromy_eq_apply_one (Γ := γ) rfl h₀).trans ?_
  change Bundle.mk (p 1) (w.weight (p.subpath 0 1) * g) = _
  rw [Path.subpath_zero_one, w.weight_cast, p.target]
  rfl

end PathWeight

end B0192
