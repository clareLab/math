module

public import B0194.Rank.SubfieldIncidence
public import B0194.Rank.SubfieldLinearization
public import B0194.Rank.GraphClassRank

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspaceOver
open scoped Classical

universe u

variable {F G : Type u} [Group F] [Group G] {k : Subfield ℂ}

def MaximalPreimagesOver (k : Subfield ℂ) (G : Type u) [Group G] : Prop :=
  ∀ (F : Type u) [Group F] (f : F →* G), LocallyIndicable f.ker → IsMaximalRank (tauFun k F)

theorem MaximalPreimagesOver.comap (h : MaximalPreimagesOver k G) (f : F →* G)
    (hf : LocallyIndicable f.ker) : MaximalPreimagesOver k F :=
  fun _ _ g hg => h _ (f.comp g) (locallyIndicable_kernel_comp g f hg hf)

theorem MaximalPreimagesOver.of_injective (h : MaximalPreimagesOver k G)
    {f : F →* G} (hf : Function.Injective f) : MaximalPreimagesOver k F :=
  h.comap f (locallyIndicable_ker_injective hf)

theorem MaximalPreimagesOver.maximal (h : MaximalPreimagesOver k G) :
    IsMaximalRank (tauFun k G) :=
  h G (MonoidHom.id G) (locallyIndicable_ker_injective Function.injective_id)

theorem MaximalPreimagesOver.selection (h : MaximalPreimagesOver k G) (H : Subgroup G) :
    SelectionPreservedOver k H := by
  intro K _ i hi _ ι _ W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  let a := j.comp i
  have hv := h.comap (SemidirectProduct.rightHom : SemidirectExtension.Extension G →* G)
    SemidirectExtension.locallyIndicable_kernel
  have hd := hv _ (GroupDouble.fold a) (GroupDouble.locallyIndicable_kernel a)
  have hr : RelativelyMaximal k (GroupDouble a) ⊥ := fun p hp _ => hd p hp
  refine selection_induced_of_double hi hj ?_ bot_le hr W t
  intro x hx
  have hm : x.left ≠ 1 ∨ x.right ∉ i.range := by
    by_cases hl : x.left = 1
    · right
      rintro ⟨g, hg⟩
      exact hx ⟨g, SemidirectProduct.ext hl.symm hg⟩
    exact Or.inl hl
  obtain ⟨ψ, hψ, he, _, hn⟩ := SemidirectExtension.exists_endomorphism i.range x hm
  exact ⟨ψ, hψ, MonoidHom.ext fun g => he _ ⟨g, rfl⟩, hn⟩

theorem maximalPreimagesOver_unionClosed (k : Subfield ℂ) :
    UnionClosed.{u} (fun G _ => MaximalPreimagesOver k G) := by
  intro G _ S hs hc h F _ f hf
  have hl (s : Finset F) : ∃ K : Subgroup F, (∀ g ∈ s, g ∈ K) ∧ IsMaximalRank (tauFun k K) := by
    obtain ⟨L, hL, he⟩ := finite_subset_of_directed_cover S hs hc (s.image f)
    exact ⟨L.comap f, fun g hg => he _ (Finset.mem_image_of_mem f hg),
      h L hL _ (comapInclusion f L) (locallyIndicable_comap_kernel f hf L)⟩
  intro p hp m n A
  obtain ⟨K, hK, B, rfl⟩ := exists_subgroup_matrix (fun K => IsMaximalRank (tauFun k K)) hl A
  rw [tauFun, tau_map_subtype]
  exact hK _ (dominates_subgroup p hp K) _ _ B

theorem maximalPreimagesOver_extensionClosed (k : Subfield ℂ) :
    ExtensionClosed.{u} (fun H _ => IsAmenable H) (fun H _ => MaximalPreimagesOver k H) := by
  intro G _ K _ h ha F _ f hf
  let g := (QuotientGroup.mk' K).comp f
  have he : g.ker = K.comap f := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hh := isCoamenable_ker_of_isAmenable g (ha.subgroup g.range)
  rw [he] at hh
  exact isMaximalRank_of_relativelyMaximal _ k (relativelyMaximal_of_isCoamenable _ hh k)
    (h _ (comapInclusion f K) (locallyIndicable_comap_kernel f hf K))

theorem TreeAction.centerValuedAtiyah_over {T : TreeAction G}
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreservedOver k ((T.stab y).subgroupOf (T.stab x)))
    {d : ℕ} (hp : 0 < d) (hd : ∀ v, RankDenominator (T.stab v) d)
    (hv : ∀ v, CenterValuedAtiyah k (T.stab v)) : CenterValuedAtiyah k G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  let M := A.map (toComplexHom k G)
  obtain ⟨L, he, _⟩ := linearMatrix_over T o A
  have hk (i j g) : (linearMatrix T o M i j).coeff g ∈ k := by
    rw [← show L.map (toComplexHom k G) = linearMatrix T o M from he]
    change (toComplex k (L i j)).coeff g ∈ k
    rw [coeff_toComplex]
    exact Subtype.property _
  have h := centerRank_incidence_over (isIncidence_linearMatrix T o M) hk hs hp hd hv
  rw [centerRank_linearMatrix] at h
  change centerRank M ∈ centerTraceGroup k G
  simpa only [add_sub_cancel_right] using (centerTraceGroup k G).sub_mem h
    ((centerTraceGroup k G).nsmul_mem (centerTrace_one_mem k) (Fintype.card (LinearAux T o M)))

end B0194
