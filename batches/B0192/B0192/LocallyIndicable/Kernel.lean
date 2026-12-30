module

public import B0192.CrossedProduct.Transfer

@[expose] public section

namespace B0192

variable {G H : Type*} [Group G] [Group H]

theorem isLocallyIndicable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsLocallyIndicable G := by
  intro L hn
  exact (hn ((Subgroup.eq_bot_iff_forall L).mpr fun _ _ => Subsingleton.elim _ _)).elim

theorem isLocallyCyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsLocallyCyclic G := by
  intro L _
  exact ⟨1, fun x => Subgroup.mem_zpowers_iff.mpr ⟨0, Subsingleton.elim _ _⟩⟩

theorem isLocallyIndicable_of_ker (f : G →* H) (hk : IsLocallyIndicable f.ker)
    (hh : IsLocallyIndicable H) : IsLocallyIndicable G := by
  intro L hn hf
  have : IsMulFG L := hf
  by_cases h : L.map f = ⊥
  · have hl : L ≤ f.ker := fun g hg => MonoidHom.mem_ker.mpr
      (Subgroup.mem_bot.mp (show f g ∈ (⊥ : Subgroup H) from h ▸
        (show f g ∈ L.map f from ⟨g, hg, rfl⟩)))
    have hi := isLocallyIndicable_of_injective (Subgroup.inclusion hl)
      (Subgroup.inclusion_injective hl) hk
    have ht : (⊤ : Subgroup L) ≠ ⊥ := by
      intro he
      refine hn ((Subgroup.eq_bot_iff_forall L).mpr fun g hg => ?_)
      have ht' : (⟨g, hg⟩ : L) ∈ (⊤ : Subgroup L) := Subgroup.mem_top _
      rw [he, Subgroup.mem_bot] at ht'
      exact congrArg Subtype.val ht'
    have hfg : (⊤ : Subgroup L).FG :=
      IsMulFG.of_surjective Subgroup.topEquiv.symm.toMonoidHom Subgroup.topEquiv.symm.surjective
    obtain ⟨χ, hχ⟩ := hi ⊤ ht hfg
    refine ⟨χ.comp Subgroup.topEquiv.symm.toMonoidHom, fun y => ?_⟩
    obtain ⟨a, ha⟩ := hχ y
    exact ⟨a.val, ha⟩
  have hm : (L.map f).FG :=
    IsMulFG.of_surjective (f.subgroupMap L) (f.subgroupMap_surjective L)
  obtain ⟨χ, hχ⟩ := hh _ h hm
  exact ⟨χ.comp (f.subgroupMap L), hχ.comp (f.subgroupMap_surjective L)⟩

end B0192
