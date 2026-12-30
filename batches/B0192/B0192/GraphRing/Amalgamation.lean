module

public import B0192.Tree.CosetStabilizer
public import B0192.Tree.TwoSyllables

public section

namespace B0192

universe u

variable {A B G : Type u} [Group A] [Group B] [Group G]
  {l : A →* G} {r : B →* G} {a : A} {b : B}

theorem IsAmalgam.embeddable (h : IsAmalgam l r a b)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (ha : IsHughesFreeEmbeddable A) (hb : IsHughesFreeEmbeddable B) :
    IsHughesFreeEmbeddable G := by
  have hL := isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hl) ha
  have hR := isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hr) hb
  have hi := cosetTree_locallyIndicable h.isTree hL.1 hR.1 (by rw [h.intersection]; infer_instance)
  exact (groupCombination _ (cosetTreeAction _ _ h.isTree)
    (cosetTree_stabilizer h.isTree (P := @IsHughesFreeEmbeddable)
      isHughesFreeEmbeddable_of_mulEquiv hL hR)).mpr hi

theorem IsAmalgam.hereditarily_embeddable (h : IsAmalgam l r a b)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hb : IsHereditarilyHughesFreeEmbeddable B) :
    IsHereditarilyHughesFreeEmbeddable G := by
  have hL := isHereditarilyHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hl) ha
  have hR := isHereditarilyHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hr) hb
  have hi := (h.embeddable hl hr
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤))
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hb ⊤))).1
  exact hereditaryGroupCombination _ (cosetTreeAction _ _ h.isTree) hi
    (cosetTree_stabilizer h.isTree
      (P := @IsHereditarilyHughesFreeEmbeddable)
      isHereditarilyHughesFreeEmbeddable_of_mulEquiv hL hR)

theorem isHughesFreeEmbeddable_amalgamQuotient
    (ha : IsHughesFreeEmbeddable A) (hb : IsHughesFreeEmbeddable B)
    (h₁ : a ≠ 1) (h₂ : b ≠ 1) : IsHughesFreeEmbeddable (AmalgamQuotient a b) := by
  obtain ⟨hl, hr⟩ := injective_amalgamMap ha.1 hb.1 h₁ h₂
  exact (isAmalgam_quotient a b).embeddable hl hr ha hb

theorem isHereditarilyHughesFreeEmbeddable_amalgamQuotient
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hb : IsHereditarilyHughesFreeEmbeddable B)
    (h₁ : a ≠ 1) (h₂ : b ≠ 1) :
    IsHereditarilyHughesFreeEmbeddable (AmalgamQuotient a b) := by
  have hA := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)
  have hB := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hb ⊤)
  obtain ⟨hl, hr⟩ := injective_amalgamMap hA.1 hB.1 h₁ h₂
  exact (isAmalgam_quotient a b).hereditarily_embeddable hl hr ha hb

end B0192
