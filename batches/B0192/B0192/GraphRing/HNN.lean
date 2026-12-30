module

public import B0192.Tree.HNNStabilizer
public import B0192.Tree.HNNPresentation

public section

namespace B0192.IsHNN

open MulAction

universe u

variable {A G : Type u} [Group A] [Group G] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem embeddable (hl : Function.Injective l) (ha : IsHughesFreeEmbeddable A)
    (hg : IsLocallyIndicable G) : IsHughesFreeEmbeddable G := by
  apply (groupCombination _ h.treeAction _).mpr hg
  intro x
  exact isHughesFreeEmbeddable_of_mulEquiv (h.stabilizer_equiv hl x).some ha

theorem hereditarily_embeddable (hl : Function.Injective l)
    (ha : IsHereditarilyHughesFreeEmbeddable A) (hg : IsLocallyIndicable G) :
    IsHereditarilyHughesFreeEmbeddable G := by
  apply hereditaryGroupCombination _ h.treeAction hg
  intro x
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv (h.stabilizer_equiv hl x).some ha

theorem locallyIndicable (hl : Function.Injective l) (ha : IsLocallyIndicable A)
    (L : Subgroup G) [IsCyclic L] (hL : ∀ a b, R a b → l a ∈ L) :
    IsLocallyIndicable G := by
  apply locallyCyclicCombination _ h.treeAction _ (h.locallyCyclic L hL)
  intro x
  obtain ⟨e⟩ := h.stabilizer_equiv hl x
  exact isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective ha

theorem lewin_of_free {ι : Type u} (hl : Function.Injective l)
    (f : A →* FreeGroup ι) (hf : Function.Injective f)
    (L : Subgroup G) [IsCyclic L] (hL : ∀ a b, R a b → l a ∈ L) :
    IsLewin G := by
  apply lewinCombination _ h.treeAction _ (h.locallyCyclic L hL)
  intro x
  obtain ⟨e⟩ := h.stabilizer_equiv hl x
  exact isLewin_of_injective_freeGroup (f.comp e.symm.toMonoidHom) (hf.comp e.symm.injective)

omit h

theorem hereditarily_embeddable_quotient (h : IsHNN l t (fun _ _ => False))
    (hA : IsHereditarilyHughesFreeEmbeddable A) {a b : A} (ha : a ≠ 1) (hb : b ≠ 1) :
    IsHereditarilyHughesFreeEmbeddable
      (G ⧸ Subgroup.normalClosure {conjugacyRelator l t a b}) := by
  have hi := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hA ⊤)).1
  let q := QuotientGroup.mk' (Subgroup.normalClosure {conjugacyRelator l t a b})
  have hh := h.quotient a b
  have hl := hh.injective hi ha hb
  apply hh.hereditarily_embeddable hl hA
  apply hh.locallyIndicable hl hi (Subgroup.zpowers (q (l a)))
  rintro _ _ ⟨rfl, rfl⟩
  exact Subgroup.mem_zpowers _

end B0192.IsHNN
