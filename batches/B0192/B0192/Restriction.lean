module

public import B0192.Propositions

@[expose] public section

namespace B0192

universe u

theorem CrossedProduct.sub_mono {K G : Type u} [DivisionRing K] [Group G]
    (X : CrossedProduct K G) {M L : Subgroup G} (h : M ≤ L) : X.sub M ≤ X.sub L :=
  Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem isLocallyIndicable_of_le {G : Type*} [Group G] {M L : Subgroup G} (h : M ≤ L)
    (hL : IsLocallyIndicable L) : IsLocallyIndicable M := by
  intro H hH hfg
  let f : M →* L := Subgroup.inclusion h
  have hf : Function.Injective f := Subgroup.inclusion_injective h
  have hfg' : (H.map f).FG := by
    have := hfg
    exact IsMulFG.of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H)
  obtain ⟨χ, hχ⟩ := hL (H.map f)
    (fun hb => hH ((Subgroup.map_eq_bot_iff_of_injective H hf).1 hb)) hfg'
  exact ⟨χ.comp (H.equivMapOfInjective f hf).toMonoidHom,
    hχ.comp (H.equivMapOfInjective f hf).surjective⟩

theorem hughesFree_restriction : HughesFreeRestriction.{u} := by
  intro G K _ _ X L M i hML hi
  obtain ⟨hLI, hinj, -, hfree⟩ := hi
  let F := X.coefficientField i M
  let ι : X.sub M →+* X.sub L := Subring.inclusion (X.sub_mono hML)
  have hmem : ∀ s : X.sub M, i.map (ι s) ∈ F := fun s =>
    Subfield.subset_closure ⟨ι s, s.2, rfl⟩
  refine ⟨⟨F, (i.map.comp ι).codRestrict F hmem⟩,
    ⟨isLocallyIndicable_of_le hML hLI, ?_, ?_, ?_⟩, F.subtype, ?_⟩
  · intro a b hab
    have h1 : i.map (ι a) = i.map (ι b) := congrArg Subtype.val hab
    have h2 : ((ι a : X.sub L) : X.R) = ((ι b : X.sub L) : X.R) :=
      congrArg Subtype.val (hinj h1)
    exact Subtype.ext h2
  · rw [DivRep.IsEpic, eq_top_iff]
    rintro x -
    have hle : F ≤ (Subfield.closure
        (Set.range ((i.map.comp ι).codRestrict F hmem))).map F.subtype := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact Subfield.mem_map.2 ⟨⟨i.map y, Subfield.subset_closure ⟨y, hy, rfl⟩⟩,
        Subfield.subset_closure ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 (hle x.2)
    rwa [show y = x from Subtype.ext hyx] at hy
  · intro H hH hne hfg χ hχ t ht
    have hi' := hfree H (hH.trans hML) hne hfg χ hχ t ht
    rw [linearIndependent_iff'] at hi' ⊢
    intro s g hg n hn
    have key : ∀ n, ((g n : F) : i.D) ∈ X.coefficientField i (χ.ker.map H.subtype) := by
      intro n
      have hle : X.coefficientField ⟨F, (i.map.comp ι).codRestrict F hmem⟩
          (χ.ker.map H.subtype) ≤
          (X.coefficientField i (χ.ker.map H.subtype)).comap F.subtype := by
        refine Subfield.closure_le.2 ?_
        rintro _ ⟨s, hs, rfl⟩
        exact Subfield.subset_closure ⟨ι s, hs, rfl⟩
      exact hle (g n).2
    have h4 := hi' s (fun n => ⟨((g n : F) : i.D), key n⟩) ?_ n hn
    · have h5 : ((g n : F) : i.D) = 0 := congrArg Subtype.val h4
      have h6 : (g n : F) = 0 := Subtype.ext h5
      exact Subtype.ext h6
    · have h2 := congrArg F.subtype hg
      rw [map_sum, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun n _ => ?_
      change ((g n : F) : i.D) * i.map (X.subUnit L ⟨t, hH.trans hML t.2⟩) ^ n =
        F.subtype ((g n : F) * ((i.map.comp ι).codRestrict F hmem)
          (X.subUnit M ⟨t, hH t.2⟩) ^ n)
      rw [map_mul, map_zpow₀]
      rfl
  · intro s s' h
    exact congrArg i.map (Subtype.ext h)

end B0192
