module

public import B0194.Rank.RelativeTree

@[expose] public noncomputable section

namespace B0194

open scoped Classical

universe u v

theorem IsAmenable.map_equiv {G H : Type*} [Group G] [Group H] (e : H ≃* G)
    (h : IsAmenable H) : IsAmenable G := by
  intro S η hη
  obtain ⟨P, hp, hs⟩ := h (S.image e.symm) η hη
  refine ⟨P.image e, hp.image _, fun s h' => ?_⟩
  have he : (P.image e).image (s * ·) = (P.image (e.symm s * ·)).image e := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => by simp
  rw [he, ← Finset.image_symmDiff _ _ e.injective, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  exact hs _ (Finset.mem_image_of_mem _ h')

theorem IsAmenable.of_injective {G H : Type*} [Group G] [Group H] {i : G →* H}
    (hi : Function.Injective i) (h : IsAmenable H) : IsAmenable G :=
  IsAmenable.map_equiv (MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), i.rangeRestrict_surjective⟩).symm
    (h.subgroup i.range)

def TreeAction.liftAction {G : Type (max u v)} {H : Type v} [Group G] [Group H]
    (T : TreeAction H) (p : G →* H) : TreeAction G where
  V := ULift.{u} T.V
  graph := T.graph.comap Equiv.ulift
  isTree := (SimpleGraph.Iso.comap Equiv.ulift T.graph).isTree_iff.mpr T.isTree
  act :=
    { smul := fun g x => ⟨p g • x.down⟩
      one_smul := fun x => by change ULift.up (p 1 • x.down) = x; simp
      mul_smul := fun g h x => by
        change ULift.up (p (g * h) • x.down) = ULift.up (p g • p h • x.down)
        rw [map_mul, mul_smul] }
  adj_smul g _ _ h := T.adj_smul (p g) h
  not_inversion g _ _ h hx hy :=
    T.not_inversion (p g) h (congrArg ULift.down hx) (congrArg ULift.down hy)

theorem classB_isoClosed : IsoClosed ClassB.{u} := by
  intro G H _ _ e h P hi h1 hs hu ht he
  exact hi G H e (h P hi h1 hs hu ht he)

def ExtensionsInClassB (H : Type v) [Group H] : Prop :=
  ∀ (G : Type (max u v)) [Group G] (p : G →* H), ClassB p.ker → ClassB G

theorem ExtensionsInClassB.comap {H L : Type v} [Group H] [Group L]
    (h : ExtensionsInClassB.{u,v} H) {i : L →* H} (hi : Function.Injective i) :
    ExtensionsInClassB.{u,v} L := by
  intro G _ p hp
  apply h G (i.comp p)
  have he : (i.comp p).ker = p.ker := by
    ext x
    exact ⟨fun hx => hi ((show i (p x) = 1 from hx).trans (map_one i).symm),
      fun hx => (congrArg i (show p x = 1 from hx)).trans (map_one i)⟩
  rwa [he]

theorem classB_comap {G : Type (max u v)} {H : Type v} [Group G] [Group H]
    {p : G →* H} (hp : ClassB p.ker) {L : Subgroup H} (h : ExtensionsInClassB.{u,v} L) :
    ClassB (L.comap p) := by
  apply h _ (comapInclusion p L)
  have hl : p.ker ≤ L.comap p := by
    intro x hx
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact L.one_mem
  have he : (comapInclusion p L).ker = p.ker.subgroupOf (L.comap p) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact Subtype.ext_iff
  rw [he]
  exact classB_isoClosed _ _ (Subgroup.subgroupOfEquivOfLe hl).symm hp

theorem ClassB.extensions {H : Type v} [Group H] (h : ClassB H) :
    ExtensionsInClassB.{u,v} H := by
  refine h ExtensionsInClassB.{u,v} (fun _ _ _ _ e he =>
    he.comap (i := e.symm.toMonoidHom) e.symm.injective) ?_
    (fun _ _ L he => he.comap L.subtype_injective) ?_ ?_ ?_
  · intro Q _ _ G _ p hp
    have ht : p.ker = ⊤ := top_unique fun _ _ => Subsingleton.elim _ _
    exact classB_isoClosed _ _ ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv) hp
  · intro Q _ S hs hc ha G _ p hp P hi h1 hsub hu ht he
    apply hu G ((fun L => L.comap p) '' S)
    · rw [directedOn_image]
      intro a h1 b h2
      obtain ⟨c, h3, hac, hbc⟩ := hs a h1 b h2
      exact ⟨c, h3, Subgroup.comap_mono hac, Subgroup.comap_mono hbc⟩
    · intro g
      obtain ⟨L, hl, hg⟩ := hc (p g)
      exact ⟨_, ⟨L, hl, rfl⟩, hg⟩
    · rintro _ ⟨L, hl, rfl⟩
      exact classB_comap hp (ha L hl) P hi h1 hsub hu ht he
  · intro Q _ T ha G _ p hp P hi h1 hsub hu ht he
    apply ht G (TreeAction.liftAction.{u,v} T p)
    intro x
    have hx : (TreeAction.liftAction.{u,v} T p).stab x = (T.stab x.down).comap p := by
      ext g
      change ULift.up (p g • x.down) = x ↔ p g • x.down = x.down
      exact ⟨fun hy => congrArg ULift.down hy, fun hy => congrArg ULift.up hy⟩
    rw [hx]
    exact classB_comap hp (ha x.down) P hi h1 hsub hu ht he
  · intro Q _ L _ ha ham G _ p hp P hi h1 hsub hu ht he
    have : (L.comap p).Normal := Subgroup.Normal.comap inferInstance p
    apply he G (L.comap p) (classB_comap hp ha P hi h1 hsub hu ht he)
    let f := (QuotientGroup.mk' L).comp p
    have hf : f.ker = L.comap p := by ext x; exact QuotientGroup.eq_one_iff _
    let e := QuotientGroup.quotientMulEquivOfEq hf.symm
    exact IsAmenable.of_injective (i := (QuotientGroup.kerLift f).comp e.toMonoidHom)
      ((QuotientGroup.kerLift_injective f).comp e.injective) ham

end B0194
