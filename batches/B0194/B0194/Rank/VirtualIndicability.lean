module

public import B0194.Rank.IndicableTreeRanks
public import B0194.Rank.CosetReflection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace SemidirectProduct

universe u

variable {G H : Type u} [Group G] [Group H]

theorem locallyIndicable_of_kernel (f : G →* H) (hk : LocallyIndicable f.ker)
    (hh : LocallyIndicable H) : LocallyIndicable G := by
  intro K hn hg
  by_cases h : K.map f = ⊥
  · have he : K ≤ f.ker := fun g h' => h.le (show f g ∈ K.map f from ⟨g, h', rfl⟩)
    let j := Subgroup.inclusion he
    have ht : j.range ≠ ⊥ := by
      intro ht
      apply hn
      refine eq_bot_iff.mpr fun g hg => ?_
      have hx : j ⟨g, hg⟩ = 1 := ht.le (show j ⟨g, hg⟩ ∈ j.range from ⟨_, rfl⟩)
      exact congrArg Subtype.val hx
    have : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hg
    have : Group.FG j.range := Group.fg_of_surjective j.rangeRestrict_surjective
    obtain ⟨p, hp⟩ := hk _ ht ((Group.fg_iff_subgroup_fg j.range).mp inferInstance)
    exact ⟨p.comp j.rangeRestrict, hp.comp j.rangeRestrict_surjective⟩
  obtain ⟨p, hp⟩ := hh _ h (Subgroup.FG.map_hom hg f)
  exact ⟨p.comp (f.subgroupMap K), hp.comp (f.subgroupMap_surjective K)⟩

theorem locallyIndicable_comap_kernel (f : G →* H) (hk : LocallyIndicable f.ker)
    (L : Subgroup H) : LocallyIndicable (comapInclusion f L).ker := by
  let i := comapInclusion f L
  let j := ((L.comap f).subtype.comp i.ker.subtype).codRestrict f.ker
    fun t => congrArg Subtype.val (show i t = 1 from t.property)
  exact locallyIndicable_of_injective j
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => x.val) h))) hk

theorem VirtuallyLocallyIndicable.of_kernel (f : G →* H) (hk : LocallyIndicable f.ker)
    (hh : VirtuallyLocallyIndicable H) : VirtuallyLocallyIndicable G := by
  obtain ⟨L, _, hl⟩ := hh
  exact ⟨L.comap f, inferInstance,
    locallyIndicable_of_kernel (comapInclusion f L) (locallyIndicable_comap_kernel f hk L) hl⟩

theorem SemidirectExtension.locallyIndicable_kernel :
    LocallyIndicable (rightHom : Extension G →* G).ker := by
  let p : Extension G →* G := rightHom
  intro H hn hg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  have hr (x : p.ker) : x.val.right = 1 := x.property
  have he : ∃ t : H, t.val.val.left ≠ 1 := by
    by_contra! h1
    exact hn (eq_bot_iff.mpr fun x hx =>
      Subtype.ext (SemidirectProduct.ext (h1 ⟨x, hx⟩) (hr x)))
  obtain ⟨t, ht⟩ := he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ht
  let f : H →* Multiplicative ℤ :=
    { toFun := fun x => x.val.val.left k
      map_one' := rfl
      map_mul' := fun x y => by
        change x.val.val.left k * y.val.val.left (x.val.val.right⁻¹ * k) = _
        rw [hr x.val, inv_one, one_mul] }
  exact exists_surjective_int_of_nontrivial f ⟨t, hk⟩

theorem SemidirectExtension.virtuallyLocallyIndicable (hv : VirtuallyLocallyIndicable G) :
    VirtuallyLocallyIndicable (Extension G) :=
  VirtuallyLocallyIndicable.of_kernel rightHom locallyIndicable_kernel hv

theorem VirtuallyLocallyIndicable.reflects_ppClosure (hv : VirtuallyLocallyIndicable G)
    {i : H →* G} (hi : Function.Injective i) {ι : Type u} [Fintype ι]
    (X : InvariantSubspace ι H) (hx : PPClosure (induced hi X)) : PPClosure X := by
  obtain ⟨L, _, hl⟩ := hv
  exact reflects_ppClosure_of_finiteIndex L hl.selectionInduction hi X hx

theorem VirtuallyLocallyIndicable.selectionInduction (hv : VirtuallyLocallyIndicable G) :
    SelectionInduction G := by
  intro K _ i hi ι _ W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  exact PPSubspace.selection_induced_semidirect hi W t (fun X =>
    (SemidirectExtension.virtuallyLocallyIndicable hv).reflects_ppClosure
      (i := j.comp i) (hj.comp hi) X)

end B0194
