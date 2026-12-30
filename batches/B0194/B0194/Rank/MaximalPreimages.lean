module

public import B0194.Rank.DoubleKernel
public import B0194.Rank.DoubleMaximality
public import B0194.Rank.LocalTreeApproximation
public import B0194.Rank.LocalTransfer

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u

variable {F G H : Type u} [Group F] [Group G] [Group H]

def MaximalComplexRank (G : Type u) [Group G] : Prop :=
  IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A)

def MaximalPreimages (G : Type u) [Group G] : Prop :=
  ∀ (F : Type u) [Group F] (f : F →* G), LocallyIndicable f.ker → MaximalComplexRank F

theorem locallyIndicable_kernel_comp (f : F →* G) (g : G →* H)
    (hf : LocallyIndicable f.ker) (hg : LocallyIndicable g.ker) :
    LocallyIndicable (g.comp f).ker := by
  let L := g.ker
  exact locallyIndicable_of_kernel (comapInclusion f L) (locallyIndicable_comap_kernel f hf L) hg

theorem locallyIndicable_of_subsingleton [Subsingleton G] : LocallyIndicable G := by
  intro K h _
  exact False.elim (h (eq_bot_iff.mpr fun x _ => Subsingleton.elim x 1))

theorem locallyIndicable_ker_injective {f : F →* G} (hf : Function.Injective f) :
    LocallyIndicable f.ker := by
  have : Subsingleton f.ker := ⟨fun x y => Subtype.ext (hf
    ((show f x.val = 1 from x.property).trans (show f y.val = 1 from y.property).symm))⟩
  exact locallyIndicable_of_subsingleton

theorem MaximalPreimages.comap (h : MaximalPreimages G) (f : F →* G)
    (hf : LocallyIndicable f.ker) : MaximalPreimages F := by
  intro K _ g hg
  exact h K (f.comp g) (locallyIndicable_kernel_comp g f hg hf)

theorem MaximalPreimages.of_injective (h : MaximalPreimages G)
    {f : F →* G} (hf : Function.Injective f) : MaximalPreimages F :=
  h.comap f (locallyIndicable_ker_injective hf)

theorem MaximalPreimages.maximal (h : MaximalPreimages G) : MaximalComplexRank G :=
  h G (MonoidHom.id G) (locallyIndicable_ker_injective Function.injective_id)

theorem MaximalPreimages.selection (h : MaximalPreimages G) : SelectionInduction G := by
  intro K _ i hi ι _ W t
  apply PPSubspace.selection_induced_semidirect hi W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  intro X hx
  let a := j.comp i
  have hv := h.comap (SemidirectProduct.rightHom : SemidirectExtension.Extension G →* G)
    SemidirectExtension.locallyIndicable_kernel
  have hd := hv _ (GroupDouble.fold a) (GroupDouble.locallyIndicable_kernel a)
  exact (ppClosure_of_maximal_double (i := a) (hj.comp hi) hd X).mp hx

theorem maximalPreimages_treeClosed : TreeClosed.{u} (fun G _ => MaximalPreimages G) := by
  intro G _ T h F _ f hf
  have hh (v : T.V) : MaximalPreimages ((T.comap f).stab v) :=
    (h v).comap (comapInclusion f (T.stab v))
      (locallyIndicable_comap_kernel f hf (T.stab v))
  apply TreeAction.maximal_vnRank_of_selection (T := T.comap f) _ (fun v => (hh v).maximal)
  intro x y _ K _ i hi _ ι _ W t
  exact (hh x).selection K i hi ι W t

theorem maximalPreimages_unionClosed : UnionClosed.{u} (fun G _ => MaximalPreimages G) := by
  intro G _ S hs hc h F _ f hf
  classical
  have hl (s : Finset F) : ∃ K : Subgroup F, (∀ g ∈ s, g ∈ K) ∧ MaximalComplexRank K := by
    obtain ⟨L, hL, he⟩ := finite_subset_of_directed_cover S hs hc (s.image f)
    exact ⟨L.comap f, fun g hg => he _ (Finset.mem_image_of_mem f hg),
      h L hL _ (comapInclusion f L) (locallyIndicable_comap_kernel f hf L)⟩
  intro p hp m n A
  obtain ⟨K, hK, B, rfl⟩ := exists_subgroup_matrix (fun K => MaximalComplexRank K) hl A
  change _ = vnRank _
  rw [vnRank_map_subtype]
  refine hK (p.comap (mapDomainRingHom ℂ K.subtype)) ?_ m n B
  intro r s C
  change vnRank C ≤ _
  rw [← vnRank_map_hom K.subtype_injective C]
  exact hp _ _ _

theorem VirtuallyLocallyIndicable.maximalPreimages (h : VirtuallyLocallyIndicable G) :
    MaximalPreimages G := by
  intro F _ f hf
  exact maximal_vnRank ((VirtuallyLocallyIndicable.of_kernel f hf h).isMaximalRank ⊤)

theorem ClassL.maximalPreimages (h : ClassL G) : MaximalPreimages G :=
  h (fun H _ => MaximalPreimages H)
    (fun _ _ _ _ e h' => h'.of_injective (f := e.symm.toMonoidHom) e.symm.injective)
    (fun _ _ h' => h'.maximalPreimages)
    (fun _ _ K h' => h'.of_injective K.subtype_injective)
    maximalPreimages_unionClosed maximalPreimages_treeClosed

theorem ClassT.toClassL (h : ClassT G) : ClassL G := by
  intro P hi hv _ hu ht
  apply h P hi _ hu ht
  intro K _ hK
  exact hv K ⟨⊥, inferInstance, locallyIndicable_of_subsingleton⟩

end B0194
