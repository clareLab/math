module

public import B0192.GraphRing.HNN

public section

namespace B0192.IsHNN

open MulAction

universe u

variable {A G D : Type u} [Group A] [Group G] [Group D] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem subsingleton_stabilizer (q : G →* D) (hq : Function.Injective (q.comp l))
    (v : (h.treeAction.restrict q.ker).V) : Subsingleton (stabilizer q.ker v) := by
  change G ⧸ l.range at v
  change Subsingleton (stabilizer q.ker v)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  have he (x : stabilizer q.ker (↑g : G ⧸ l.range)) : x.val.val = 1 := by
    have hx : (↑(x.val.val * g) : G ⧸ l.range) = ↑g := mem_stabilizer_iff.mp x.2
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hx.symm
    have hq' : q x.val.val = 1 := x.val.2
    have h1 : a = 1 := by
      apply hq
      rw [MonoidHom.comp_apply, ha, map_mul, map_inv, map_mul, hq', one_mul, inv_mul_cancel,
        map_one]
    rw [h1, map_one, eq_inv_mul_iff_mul_eq, mul_one] at ha
    exact (mul_eq_right.mp ha.symm)
  exact ⟨fun x y => Subtype.ext (Subtype.ext ((he x).trans (he y).symm))⟩

theorem locallyIndicable_of_injective (q : G →* D) (hq : Function.Injective (q.comp l))
    (hd : IsLocallyIndicable D) : IsLocallyIndicable G := by
  apply isLocallyIndicable_of_ker q _ hd
  apply locallyCyclicCombination _ (h.treeAction.restrict q.ker)
  · intro v
    have := h.subsingleton_stabilizer q hq v
    exact isLocallyIndicable_of_subsingleton _
  intro x y _
  let M := stabilizer q.ker x ⊓ stabilizer q.ker y
  have := h.subsingleton_stabilizer q hq x
  have : Subsingleton M :=
    (Subgroup.inclusion_injective (show M ≤ stabilizer q.ker x from inf_le_left)).subsingleton
  exact isLocallyCyclic_of_subsingleton _

theorem hereditarily_embeddable_of_centralizer (hr : ∀ a b, R a b → a = b)
    (ha : IsHereditarilyHughesFreeEmbeddable A) :
    IsHereditarilyHughesFreeEmbeddable G := by
  obtain ⟨q, hq, _⟩ := h.lift A (MonoidHom.id A) 1
    (by intro a b hab; simp [hr a b hab])
  have hi : Function.Injective (q.comp l) := by
    intro x y he
    exact (hq x).symm.trans (he.trans (hq y))
  have hl : Function.Injective l := fun x y he => hi (congrArg q he)
  exact h.hereditarily_embeddable hl ha (h.locallyIndicable_of_injective q hi
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (ha ⊤)).1)

end B0192.IsHNN
