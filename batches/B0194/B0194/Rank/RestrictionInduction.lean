module

public import B0194.Rank.CosetInduction

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

variable {G H ι : Type*} [Group G] [Group H] {i : H →* G} (hi : Function.Injective i)
  (L : Subgroup G)

def comapInclusion (i : H →* G) (L : Subgroup G) : L.comap i →* L :=
  (i.comp (L.comap i).subtype).codRestrict L fun x => x.property

include hi in
theorem comapInclusion_injective : Function.Injective (comapInclusion i L) :=
  fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

theorem homRestrict_translate_extend (x : L2 (ι × L)) (l : L) :
    homRestrict hi ι (rightTranslate l.val (homExtend L.subtype_injective ι x)) =
      homExtend (L.comap i).subtype_injective ι
        (homRestrict (comapInclusion_injective hi L) ι (rightTranslate l x)) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨a, h⟩ := p
  rw [homRestrict_apply, rightTranslate_apply]
  by_cases hh : i h ∈ L
  · let t : L.comap i := ⟨h, hh⟩
    exact (homExtend_apply_self L.subtype_injective x a (comapInclusion i L t * l)).trans
      (homExtend_apply_self (L.comap i).subtype_injective
        (homRestrict (comapInclusion_injective hi L) ι (rightTranslate l x)) a t).symm
  · rw [homExtend_apply_of_not_mem, homExtend_apply_of_not_mem]
    · rw [Subgroup.range_subtype]
      exact hh
    · rw [Subgroup.range_subtype]
      exact fun he => hh ((L.mul_mem_cancel_right l.property).mp he)

theorem restrictedSpace_induced (X : InvariantSubspace ι H) :
    restrictedSpace L.subtype_injective (induced hi X) =
      induced (comapInclusion_injective hi L)
        (restrictedSpace (L.comap i).subtype_injective X) := by
  apply Subtype.ext
  ext x
  change (∀ g, homRestrict hi ι (rightTranslate g (homExtend L.subtype_injective ι x)) ∈ X.1) ↔
    ∀ l : L, homExtend (L.comap i).subtype_injective ι
      (homRestrict (comapInclusion_injective hi L) ι (rightTranslate l x)) ∈ X.1
  constructor
  · intro hx l
    rw [← homRestrict_translate_extend]
    exact hx _
  intro hx g
  by_cases hg : ∃ h, i h * g ∈ L
  · obtain ⟨h, hh⟩ := hg
    have hu := hx ⟨i h * g, hh⟩
    rw [← homRestrict_translate_extend] at hu
    have hv := X.2.2 h⁻¹ _ hu
    rw [← homRestrict_rightTranslate, rightTranslate_rightTranslate, map_inv,
      inv_mul_cancel_left] at hv
    exact hv
  · have he : homRestrict hi ι (rightTranslate g (homExtend L.subtype_injective ι x)) = 0 := by
      refine lp.ext (funext fun p => ?_)
      rw [homRestrict_apply, rightTranslate_apply, homExtend_apply_of_not_mem]
      · rfl
      · rw [Subgroup.range_subtype]
        exact fun h => hg ⟨_, h⟩
    rw [he]
    exact X.1.zero_mem

end B0194
